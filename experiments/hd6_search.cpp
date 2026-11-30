#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
constexpr int bits = 50;
constexpr Int unit = Int{1} << bits;
constexpr int mesh = 32;
constexpr Int stride = unit / mesh;
struct Point { Int x, y; };
using Corners = std::array<Int, 4>;

Int mod(Int x) { return static_cast<std::uint64_t>(x) & (unit - 1); }
Int distance(Int x) { return std::min(mod(x), unit - mod(x)); }
Int factor(Int x) {
    const Int t = mod(x) - unit / 2;
    return ((static_cast<Wide>(t) * t) >> bits) + unit / 4;
}
Int term(Point p, Point q) {
    return (static_cast<Wide>(factor(p.x - q.x)) * factor(p.y - q.y)) >> bits;
}

class Path {
public:
    void add(Point p) {
        p = {mod(p.x), mod(p.y)};
        for (int i = 0; i < mesh; ++i)
            for (int j = 0; j < mesh; ++j)
                coarse[i][j] += term({i * stride, j * stride}, p);
        old.push_back(p);
    }

    void search() {
        best_value = INT64_MAX;
        for (int i = 0; i < mesh; ++i)
            for (int j = 0; j < mesh; ++j)
                improve({i * stride, j * stride}, coarse[i][j]);
        // Newton refinement can move the best corner to a stationary point.
        refine(best);
        for_tiles([&](Point origin, Corners corners) { scan(origin, stride, corners); });
    }

    bool verify(Point p, Int radius) {
        if (radius <= 4 || radius >= unit / 2) return false;
        for (Point q : old)
            if (std::min(distance(p.x - q.x), distance(p.y - q.y)) <= radius + 1)
                return false;
        best = p;
        best_value = evaluate(p);
        nodes = 0;
        verified = true;
        for_tiles([&](Point origin, Corners corners) { cover(origin, stride, corners, radius); });
        return verified;
    }

    Point best{};
    std::uint64_t nodes{};
    Int best_value{};

private:
    std::vector<Point> old;
    std::array<std::array<Int, mesh>, mesh> coarse{};
    bool verified{};

    template<class F>
    void for_tiles(F process) const {
        for (int i = 0; i < mesh; ++i)
            for (int j = 0; j < mesh; ++j) {
                const auto a = (i + 1) % mesh, b = (j + 1) % mesh;
                process({i * stride, j * stride},
                        {coarse[i][j], coarse[a][j], coarse[i][b], coarse[a][b]});
            }
    }
    Int evaluate(Point p) const {
        Int sum = 0;
        for (Point q : old) sum += term(p, q);
        return sum;
    }
    void improve(Point p, Int value) {
        if (value < best_value) {
            best_value = value;
            best = {mod(p.x), mod(p.y)};
        }
    }
    void refine(Point p) {
        double dx = 0, dy = 0;
        Int left = unit, right = unit, bottom = unit, top = unit;
        for (Point q : old) {
            Int x = mod(p.x - q.x), y = mod(p.y - q.y);
            left = std::min(left, x);
            right = std::min(right, unit - x);
            bottom = std::min(bottom, y);
            top = std::min(top, unit - y);
        }
        if (left == 0 || bottom == 0) return;
        for (int iter = 0; iter < 10; ++iter) {
            double gx = 0, gy = 0, xx = 0, yy = 0, xy = 0;
            for (Point q : old) {
                const double x = static_cast<double>(mod(p.x - q.x) - unit / 2) / unit + dx;
                const double y = static_cast<double>(mod(p.y - q.y) - unit / 2) / unit + dy;
                const double fx = x * x + .25, fy = y * y + .25;
                gx += 2 * x * fy; gy += 2 * y * fx;
                xx += 2 * fy; yy += 2 * fx; xy += 4 * x * y;
            }
            const double det = xx * yy - xy * xy;
            if (det <= 0) break;
            const double sx = (yy * gx - xy * gy) / det, sy = (xx * gy - xy * gx) / det;
            const double x = dx - sx, y = dy - sy;
            if (x * unit <= -left || x * unit >= right ||
                y * unit <= -bottom || y * unit >= top) break;
            dx = x; dy = y;
            if (std::max(std::abs(sx), std::abs(sy)) < 1e-16) break;
        }
        Point q{p.x + std::llround(dx * unit), p.y + std::llround(dy * unit)};
        improve(q, evaluate(q));
    }
    Int lower(Int side, Corners corners) const {
        const Wide denom = 4 * static_cast<Wide>(unit);
        const Int loss = (old.size() * static_cast<Wide>(side) * side + denom - 1) / denom;
        return *std::min_element(corners.begin(), corners.end()) - loss;
    }
    template<class F>
    void split(Point p, Int side, Corners c, F child, bool guide) {
        const Int h = side / 2;
        const std::array<Point, 5> q{
            Point{p.x+h,p.y}, {p.x,p.y+h}, {p.x+h,p.y+h}, {p.x+h,p.y+side}, {p.x+side,p.y+h}};
        std::array<Int, 5> v{};
        for (int i = 0; i < 5; ++i) v[i] = evaluate(q[i]);
        if (guide) {
            int i = std::min_element(v.begin(), v.end()) - v.begin();
            if (v[i] < best_value) {
                improve(q[i], v[i]);
                refine(q[i]);
            }
        }
        child(p, h, {c[0], v[0], v[1], v[2]});
        child(q[0], h, {v[0], c[1], v[2], v[4]});
        child(q[1], h, {v[1], v[2], c[2], v[3]});
        child(q[2], h, {v[2], v[4], v[3], c[3]});
    }
    void scan(Point p, Int side, Corners c) {
        if (lower(side, c) >= best_value - static_cast<Int>(8 * old.size())) return;
        if (side <= unit / (Int{1} << 23)) return;
        split(p, side, c, [&](Point q, Int h, Corners d) { scan(q,h,d); }, true);
    }
    void cover(Point p, Int side, Corners c, Int radius) {
        if (!verified) return;
        ++nodes;
        const Int error = 3 * static_cast<Int>(old.size());
        if (lower(side, c) - error > best_value + error) return;
        const Int h = side / 2;
        if (distance(p.x + h - best.x) + h <= radius &&
            distance(p.y + h - best.y) + h <= radius) return;
        if (side <= 2) { verified = false; return; }
        split(p, side, c, [&](Point q, Int t, Corners d) { cover(q,t,d,radius); }, false);
    }
};

int main(int argc, char** argv) {
    int m, n;
    if (argc != 2 || !(std::cin >> m >> n) || m < 1 || m > n || n > 16384)
        throw std::runtime_error("expected mode and then m, n, and fixed-point coordinates");
    const std::string mode = argv[1];
    if (mode != "guide" && mode != "verify" && mode != "energy") throw std::runtime_error("invalid mode");
    if (mode == "energy") {
        std::vector<Point> points;
        Wide sum = 0;
        std::cout << "n,numerator\n";
        for (int i = 0; i < n; ++i) {
            Point p{};
            if (!(std::cin >> p.x >> p.y)) throw std::runtime_error("truncated coordinates");
            for (Point q : points) sum += 2 * term(p, q);
            sum += unit / 4;
            points.push_back(p);
            const auto j = static_cast<Wide>(i + 1);
            const Wide numerator = 9 * sum - j * j * unit;
            if (numerator < INT64_MIN || numerator > INT64_MAX)
                throw std::runtime_error("energy numerator exceeds output range");
            std::cout << i + 1 << ',' << static_cast<Int>(numerator) << '\n';
        }
        return 0;
    }
    Path path;
    for (int i = 0; i < n; ++i) {
        Point p{};
        Int radius = 0;
        if (i < m || mode == "verify") {
            if (!(std::cin >> p.x >> p.y) || p.x < 0 || p.x >= unit || p.y < 0 || p.y >= unit)
                throw std::runtime_error("invalid point");
        }
        if (i >= m && mode == "guide") {
            path.search();
            p = path.best;
            std::cout << p.x << ' ' << p.y << '\n';
        }
        if (i >= m && mode == "verify") {
            if (!(std::cin >> radius) || !path.verify(p, radius)) {
                std::cerr << "unresolved global cover at " << i+1 << '\n';
                return 1;
            }
            std::cout << i + 1 << ',' << path.nodes << '\n';
        }
        path.add(p);
        if ((i+1) % 64 == 0) std::cout.flush();
    }
}
