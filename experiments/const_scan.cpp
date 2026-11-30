// Floating-point greedy B2 scan. Build with c++ -std=c++17 -O3.
// Usage: const_scan m N rng_seed [stdin [trace]]
// With "stdin", read m coordinates instead of RNG. "trace" prints insertions.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <vector>

struct Range {
    double lo = INFINITY, hi = -INFINITY, total = 0;
    int at_lo = 0, at_hi = 0, count = 0;

    void add(double v, int n) {
        if (v < lo) { lo = v; at_lo = n; }
        if (v > hi) { hi = v; at_hi = n; }
        total += v;
        ++count;
    }

    void print() const {
        std::cout << ',' << lo << ',' << at_lo << ',' << hi << ',' << at_hi
                  << ',' << total / count;
    }
};

int main(int argc, char** argv) {
    if (argc < 4) return 2;
    const int m = std::atoi(argv[1]), limit = std::atoi(argv[2]);
    if (m < 1 || limit < m || limit > 1000000) return 2;
    std::mt19937_64 rng(std::strtoull(argv[3], nullptr, 10));
    std::vector<double> points;
    points.reserve(limit);
    double c = 0.0, c_error = 0.0; // compensated sum of x_i - 1/2
    auto add_to_c = [&](double x) {
        const double add = (x - 0.5) - c_error;
        const double next = c + add;
        c_error = (next - c) - add;
        c = next;
    };
    for (int i = 0; i < m; ++i) {
        double x;
        if (argc > 4) {
            if (!(std::cin >> x) || x < 0 || x >= 1) return 2;
        } else {
            x = static_cast<double>(rng() >> 20) * 0x1p-44;
        }
        points.push_back(x);
        add_to_c(x);
    }
    std::sort(points.begin(), points.end());
    std::cout << std::setprecision(17);
    std::cout << "seed"; for (double x : points) std::cout << ',' << x;
    std::cout << "\npower,n,E,E_log,D,D_log\n";
    std::cout << "shell,last,Emin,nEmin,Emax,nEmax,Emean,Dmin,nDmin,Dmax,nDmax,Dmean,"
                 "odd_steps,antipodal,all_steps,dyadic,near_vertex_ties\n";

    Range energy, discrepancy;
    int odd = 0, antipodal = 0, all = 0, dyadic = 0, near = 0;
    double last_inserted = NAN;
    int next_power = 2;
    while (next_power < m) next_power *= 2;

    for (int n = m; n <= limit; ++n) {
        const double nf = n;
        double rank_term = c - 0.5;
        double score = 0, best = 0, runner_up = -INFINITY;
        double square_sum = 0, low = INFINITY, high = -INFINITY;
        int winner = 0;
        for (int i = 0; i < n; ++i) {
            rank_term += 1;
            const double residual = std::fma(-nf, points[i], rank_term);
            square_sum += residual * residual;
            low = std::min(low, residual);
            high = std::max(high, residual);
            score += residual;
            if (i + 1 < n && score > runner_up) {
                if (score > best) {
                    runner_up = best;
                    best = score;
                    winner = i + 1;
                } else {
                    runner_up = score;
                }
            }
        }
        const double e = 1.0 / 6.0 + 2 * square_sum / nf;
        const double d = 1 + high - low;
        if (n >= 2) {
            const double log_n = std::log(nf);
            energy.add(e / log_n, n);
            discrepancy.add(d / log_n, n);
            if (n == next_power) {
                std::cout << "power," << n << ',' << e << ',' << e / log_n
                          << ',' << d << ',' << d / log_n << '\n';
            }
        }
        if (n < limit) {
            double x = (winner + c) / nf;
            x -= std::floor(x);
            if (argc > 5) std::cout << "point," << n + 1 << ',' << x << '\n';
            if (n > m) {
                // The exact recursion makes z an odd integer regardless of tie-breaking.
                const double z_float = 2 * nf * (x - last_inserted);
                const auto z = std::llround(z_float);
                if (std::abs(z - z_float) > 1e-5 || z % 2 == 0) return 3;
                const int odd_part = n / (n & -n);
                ++all;
                dyadic += z % odd_part == 0;
                if (n % 2 == 1) {
                    ++odd;
                    antipodal += std::abs(z) == n;
                }
            }
            near += best - runner_up <= 1e-10 * nf;
            auto pos = std::lower_bound(points.begin(), points.end(), x);
            const double right = pos == points.end() ? points.front() + 1 : *pos;
            const double left = pos == points.begin() ? points.back() - 1 : *(pos - 1);
            if (right - x < 0.499999 / nf || x - left < 0.499999 / nf) {
                return 4;
            }
            points.insert(pos, x);
            add_to_c(x);
            last_inserted = x;
        }
        if (n == next_power || n == limit) {
            if (energy.count) {
                std::cout << "shell," << n;
                energy.print();
                discrepancy.print();
                std::cout << ',' << odd << ',' << antipodal << ',' << all << ','
                          << dyadic << ',' << near << '\n';
            }
            energy = {};
            discrepancy = {};
            odd = antipodal = all = dyadic = near = 0;
            next_power *= 2;
        }
    }
}
