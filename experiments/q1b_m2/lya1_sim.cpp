#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Vec = std::vector<double>;
constexpr double tie = 1e-9;
constexpr double barrier = 1.0 / 24;
constexpr double knot_tolerance = 2e-14;

double wrap(double x) { return x - std::floor(x); }
double shift_knot(double p, double shift) {
    if (shift > 0 && p >= 1-shift) return p-(1-shift);
    if (shift < 0 && p < -shift) return std::min(p+(1+shift), std::nextafter(1.0,0.0));
    return std::min(p+shift,std::nextafter(1.0,0.0));
}

double distance(double a, double b) { return std::abs(std::remainder(a - b, 1.0)); }

struct Greedy {
    const Vec& x;
    int n;
    double offset;
    Vec virtual_p, actual;
    int first;

    Greedy(const Vec& points, bool all_grid)
        : x(points), n(x.size()), virtual_p(n + 1), actual(n) {
        long double sum = 0;
        for (double p : x) sum += p - .5;
        offset = double(sum);
        long double score = 0;
        for (int i = 0; i + 1 < n; ++i) {
            score += (long double)offset + i + .5L - (long double)n * x[i];
            virtual_p[i + 1] = double(-2 * score / n);
        }
        const double lowest = *std::min_element(virtual_p.begin(), virtual_p.end());
        first = int(std::find_if(virtual_p.begin(), virtual_p.end() - 1,
                                [&](double p) { return p <= lowest + tie; }) - virtual_p.begin());
        // A near-tied virtual value on an invalid branch is not an allowable exact pick.
        while (first < n && (!local(first) || virtual_p[first] > lowest + tie)) ++first;
        if (first == n) throw std::runtime_error("missing global candidate");
        if (all_grid) {
            double base = center(0), w = wrap(base);
            int k = int(std::upper_bound(x.begin(), x.end(), w) - x.begin()) +
                    int(std::floor(base)) * n;
            for (int i = 0; i < n; ++i) {
                double y = center(i);
                while (point(k) <= y) ++k;
                actual[i] = eval(y, k);
            }
        }
    }

    double center(int k) const { return (k + offset) / n; }
    double point(int k) const {
        int r = (k % n + n) % n;
        return x[r] + (k - r) / n;
    }
    bool local(int k) const { return point(k - 1) < center(k) && center(k) < point(k); }
    double eval(double y, int k) const {
        double d = y - center(k);
        return virtual_p[(k % n + n) % n] + n * d * d;
    }
    double eval(double y) const {
        y = wrap(y);
        return eval(y, int(std::upper_bound(x.begin(), x.end(), y) - x.begin()));
    }
    std::array<double, 3> valleys(double s) const {
        const double lowest = *std::min_element(virtual_p.begin(), virtual_p.end());
        const double y = wrap(center(first));
        double outside = std::min(eval(y - s), eval(y + s)), high = lowest;
        int count = 0;
        for (int k = 0; k < n; ++k) {
            if (!local(k)) continue;
            high = std::max(high, virtual_p[k]);
            count += virtual_p[k] <= lowest + .5/n;
            if (distance(center(k), y) > s) outside = std::min(outside, virtual_p[k]);
        }
        return {n * std::max(0.0, outside - lowest), count * s, n * (high - lowest)};
    }
};

struct Knot {
    double x, f, slope, integral, moment;
};

struct Field {
    double h;
    std::vector<Knot> knots;
    double low, high, v = 0;

    Field(const Vec& x, double width, bool primitives) : h(width) {
        double f = -double(x.size()) * h;
        int slope_units = 0;
        for (double p : x) {
            f += std::max(0.0, 1 - distance(p, 0) / h);
            if (p > 0 && p <= h) ++slope_units;
            if (p == 0 || p > 1 - h) --slope_units;
        }
        low = high = f;
        double slope = slope_units/h, left = 0, integral = 0, moment = 0;
        knots.reserve(3 * x.size() + 1);
        knots.push_back({0, f, slope, 0, 0});
        const int n = int(x.size());
        const std::array<double, 3> shifts{-h, 0, h};
        const std::array<int, 3> change{1, -2, 1};
        std::array<int, 3> idx{
            int(std::lower_bound(x.begin(), x.end(), h) - x.begin()),
            0,
            int(std::lower_bound(x.begin(), x.end(), 1-h) - x.begin())};
        const auto limit = std::array<int, 3>{idx[0]+n, n, idx[2]+n};
        int pivot = 0;
        while (pivot < 3) {
            std::array<double, 3> next{1, 1, 1};
            for (int j = 0; j < 3; ++j)
                if (idx[j] < limit[j]) next[j] = shift_knot(x[idx[j] % n], shifts[j]);
            pivot = int(std::min_element(next.begin(), next.end()) - next.begin());
            const double right = next[pivot];
            if (right == 1) break;
            ++idx[pivot];
            if (right == 0) continue; // Its jump is in the right derivative at zero.
            double d = right - left, g = f + slope*d;
            v += d*(f*f+f*g+g*g)/6;
            if (primitives) {
                integral += d*(f+g)/2;
                moment += d*(left*(f+g)/2+d*(f+2*g)/6);
            }
            low = std::min(low, g);
            high = std::max(high, g);
            slope += change[pivot]/h;
            knots.push_back({right, g, slope, integral, moment});
            f = g;
            left = right;
        }
        double d = 1-left, g = f + slope*d;
        v += d*(f*f+f*g+g*g)/6;
    }

    std::array<double, 2> primitive(double y) const {
        auto it = std::upper_bound(knots.begin(), knots.end(), y,
                                  [](double a, const Knot& b) { return a < b.x; });
        const Knot& k = *std::prev(it);
        double d = y-k.x, f = k.f, g = f+k.slope*d, integral = d*(f+g)/2;
        return {k.integral + integral, k.moment + k.x*integral+d*d*(f+2*g)/6};
    }

    double weighted(double a, double b, double zero) const {
        double result = 0;
        while (a < b) {
            double period = std::floor(a), end = std::min(b, period+1);
            auto l = primitive(a-period), r = primitive(end-period);
            result += (r[1]-l[1])+(period-zero)*(r[0]-l[0]);
            a = end;
        }
        return result;
    }

    double at_tent(double y) const {
        return (weighted(y-h, y, y-h) - weighted(y, y+h, y+h))/h;
    }
};

double cross(const Field& a, const Field& b) {
    size_t i = 0, j = 0;
    double left = 0, integral = 0;
    while (left < 1) {
        double r1 = i+1 < a.knots.size() ? a.knots[i+1].x : 1;
        double r2 = j+1 < b.knots.size() ? b.knots[j+1].x : 1;
        double right = std::min(r1, r2), d = right-left;
        const Knot& u = a.knots[i];
        const Knot& v = b.knots[j];
        double p = u.f + u.slope*(left-u.x), q = v.f + v.slope*(left-v.x);
        double dp = u.slope*d, dq = v.slope*d;
        integral += d*(p*q+(p*dq+q*dp)/2+dp*dq/3)/2;
        i += r1 == right;
        j += r2 == right;
        left = right;
    }
    return integral;
}

int occupancy(const Vec& x, double h) {
    int n = int(x.size()), lo = n, hi = 0, j = 0, k = 0, count = 0;
    // Sweep half-open windows (a,a+h], grouping numerically coincident events.
    int pivot = int(std::lower_bound(x.begin(), x.end(), h) - x.begin());
    count = pivot;
    while (j < n || k < n) {
        auto entering = [&]() { return k < n ? shift_knot(x[(pivot+k)%n],-h) : 2.0; };
        double t = std::min(j < n ? x[j] : 2.0, entering());
        while (j < n && x[j] <= t+knot_tolerance) { ++j; --count; }
        while (k < n && entering() <= t+knot_tolerance) { ++k; ++count; }
        lo = std::min(lo, count);
        hi = std::max(hi, count);
    }
    return hi-lo;
}

void insert(Vec& x, double y) { x.insert(std::upper_bound(x.begin(), x.end(), y), y); }

void record(std::ostream& out, const std::string& id, const std::string& family,
            const std::string& origin, const std::string& split, int p, int t,
            const Vec& x, const Greedy& g) {
    double s = 1.0/p;
    Field a(x,s/2,false), b(x,s,false), c(x,2*s,false), d(x,4*s,false);
    auto valley = g.valleys(s);
    out << id << ',' << family << ',' << origin << ',' << split << ',' << p << ',' << t
        << ',' << x.size() << ',' << a.v << ',' << b.v << ',' << c.v << ',' << d.v
        << ',' << a.v-b.v/4 << ',' << b.v-c.v/4 << ',' << c.v-d.v/4
        << ',' << cross(b,c) << ',' << cross(a,b) << ',' << b.high << ',' << -b.low
        << ',' << a.high << ',' << -a.low << ',' << valley[0] << ',' << valley[1]
        << ',' << occupancy(x,s) << ',' << occupancy(x,4*s)
        << ',' << wrap(g.center(g.first)) << '\n';
}

struct Snapshot {
    Vec points;
    double criterion = -std::numeric_limits<double>::infinity();
};

void run(int p, int seed_index, double tol, std::ostream& rows, std::ostream& near,
         std::ostream& states, std::ostream& catalog) {
    const double s = 1.0/p;
    const Vec eps{0.00000001, 0.000001, 0.0001, 0.001, 0.003, -0.0001, -0.001, -0.003};
    const std::array<int,4> sizes{3,5,6,12};
    const std::array<Vec,5> ordinary{{{0,.3141592653589793}, {0,.2718281828,.6180339887},
        {0,.12,.49,.91}, {0,.147,.148,.57,.9705}, {0,.1234567,.301,.402,.843,.923}}};
    Vec x{0};
    std::string seed = "binary";
    if (seed_index >= 1 && seed_index <= int(eps.size())) {
        x = {0,.25+eps[seed_index-1],.5};
        seed = "eps" + std::to_string(seed_index);
    } else if (seed_index >= 9 && seed_index <= 12) {
        int m = sizes[seed_index-9];
        for (int r = 1; r < m; ++r) x.push_back(double(r)/m);
        seed = "lattice" + std::to_string(m);
    } else if (seed_index >= 13) {
        x = ordinary.at(seed_index-13);
        seed = "ordinary" + std::to_string(seed_index-13);
    }
    const bool ordinary_run = tol == 0 && seed_index >= 13;
    const std::string family = ordinary_run ? "ordinary" : tol > 0 ?
        "adv" + std::to_string(int(std::round(tol*100))) :
        seed_index == 0 ? "binary" : seed_index < 9 ? "near_binary" : "lattice";
    const std::string origin = seed + "_" + family;
    const std::string split = seed_index == 3 || seed_index == 7 || seed_index == 10 ||
        seed_index == 12 || seed_index >= 16 ? "test" : "train";
    const std::string prefix = std::to_string(p) + "_" + origin;
    std::array<std::array<Snapshot, 2>, 4> selected;
    double maximum = -1;
    int max_n = 0, above = 0;
    for (int n = int(x.size()); n <= 64*p; ++n) {
        Greedy g(x, tol > 0);
        int chosen = g.first;
        if (ordinary_run) {
            if (n >= 16*p) record(rows,prefix,family,origin,split,p,n-16*p,x,g);
        } else if (tol > 0 || n >= 16*p) {
            Field b(x,s,tol>0), c(x,2*s,tol>0);
            if (n >= 16*p) {
                const double delta = b.v - c.v/4;
                if (delta > maximum) { maximum=delta; max_n=n; }
                above += delta > barrier+1e-11;
                auto& bin = selected[std::min(3,(n-16*p)/(12*p))];
                double closeness = -std::abs(delta-barrier);
                if (delta > bin[0].criterion) bin[0] = {x,delta};
                if (closeness > bin[1].criterion) bin[1] = {x,closeness};
            }
            if (tol > 0) {
                double lowest = *std::min_element(g.actual.begin(),g.actual.end());
                double best = -std::numeric_limits<double>::infinity();
                int eligible = 0, local_eligible = 0, locals = 0;
                double low_other = std::numeric_limits<double>::infinity();
                for (int i = 0; i < n; ++i) {
                    double gap = g.actual[i]-lowest;
                    if (g.local(i)) {
                        ++locals;
                        if (gap > tie) low_other = std::min(low_other, gap*n);
                    }
                    if (gap > tol/n+2e-13) continue;
                    ++eligible;
                    local_eligible += g.local(i);
                    double y = wrap(g.center(i));
                    double increment = b.at_tent(y)-c.at_tent(y)/4;
                    if (increment > best + 2e-12) { best=increment; chosen=i; }
                }
                if (n >= 16*p) {
                    near << prefix << ',' << p << ',' << n << ',' << tol << ','
                         << g.valleys(s)[2] << ',' << low_other << ',' << locals << ','
                         << eligible << ',' << local_eligible << ',' << (g.actual[chosen]-lowest)*n << '\n';
                }
            }
        }
        if (n < 64*p) insert(x,wrap(g.center(chosen)));
    }
    if (ordinary_run) return;
    catalog << prefix << ',' << p << ',' << family << ',' << maximum << ',' << max_n << ',' << above << '\n';
    std::vector<int> saved;
    for (int bin = 0; bin < 4; ++bin) {
        for (int k = 0; k < 2; ++k) {
            Vec y = selected[bin][k].points;
            int n = int(y.size());
            if (std::find(saved.begin(), saved.end(), n) != saved.end()) continue;
            saved.push_back(n);
            auto id = prefix + "_" + std::to_string(n);
            states << id;
            for (double a : y) states << ',' << a;
            states << '\n';
            for (int t = 0; t <= 4*p; ++t) {
                Greedy g(y,false);
                record(rows,id,family,origin,split,p,t,y,g);
                if (t < 4*p) insert(y,wrap(g.center(g.first)));
            }
        }
    }
}

int main(int argc, char** argv) {
    std::cout << std::setprecision(17);
    if (argc == 2 && std::string(argv[1]) == "probe") {
        int p, n;
        while (std::cin >> p >> n) {
            Vec x(n);
            for (double& y : x) std::cin >> y;
            std::sort(x.begin(),x.end());
            Greedy g(x,true);
            record(std::cout,"probe","probe","probe","probe",p,0,x,g);
            Field b(x,1.0/p,true), c(x,2.0/p,true);
            for (int k = 0; k < n; ++k) {
                double y = wrap(g.center(k));
                std::cout << y << ',' << g.actual[k] << ',' << g.local(k) << ','
                          << b.at_tent(y)-c.at_tent(y)/4 << '\n';
            }
        }
        return 0;
    }
    if (argc != 3) return 2;
    int p = std::stoi(argv[1]), batch = std::stoi(argv[2]);
    if ((p != 64 && p != 128) || batch < 0 || batch >= 6) return 2;
    std::string stem = "lya1_" + std::to_string(p) + "_" + std::to_string(batch);
    auto open = [&](const std::string& suffix) {
        std::ofstream f(stem + suffix, std::ios::out);
        if (!f) throw std::runtime_error("cannot open output");
        f << std::setprecision(17);
        return f;
    };
    auto rows = open("_trace.csv"), near = open("_tol.csv"), states = open("_states.csv"),
         catalog = open("_catalog.csv");
    rows << "id,family,origin,split,p,t,n,Vhalf,Vs,V2s,V4s,Dhalf,Ds,D2s,C12,C01,"
            "max_s,negmin_s,max_half,negmin_half,gap_n,valleys_s,occ_s,occ_4s,xnext\n";
    near << "id,p,n,tol_n,spread_n,gap_distinct_n,nlocals,neligible,nlocal_eligible,chosen_gap_n\n";
    catalog << "id,p,family,peak,n_peak,states_above\n";
    auto start = std::chrono::steady_clock::now();
    if (batch == 0) for (int i = 0; i <= 8; ++i) run(p,i,0,rows,near,states,catalog);
    if (batch == 1) for (int i = 9; i <= 12; ++i) run(p,i,0,rows,near,states,catalog);
    if (batch >= 2 && batch <= 4) {
        const std::array<double,3> tols{.01,.03,.1};
        for (int i : {0,2,3,9,10,13,16}) run(p,i,tols[batch-2],rows,near,states,catalog);
    }
    if (batch == 5) for (int i = 13; i <= 17; ++i) run(p,i,0,rows,near,states,catalog);
    std::cout << stem << ' ' << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << " s\n";
}
