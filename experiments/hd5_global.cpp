// Fixed-point rational global minimizer certificate for the isolated leaders.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;

struct Point {
    Int x, y;
};
struct Leader {
    Point point;
    Int cell;
    bool reflection;
};

class Certificate {
public:
    explicit Certificate(int bits)
        : bits(bits), unit(Int{1} << bits), eighth(unit / 8) {}

    void add(Point leader) {
        for (int j = 0; j < 8; ++j)
            old.push_back({mod(leader.x + j * eighth), mod(leader.y + 5 * j * eighth)});
        const auto side = unit / mesh;
        for (int i = 0; i <= mesh / 8; ++i) {
            for (int j = 0; j <= mesh; ++j) {
                auto &sum = coarse[i][j];
                for (std::size_t k = old.size() - 8; k < old.size(); ++k)
                    sum += term(i * side, j * side, old[k]);
            }
        }
    }

    void verify(Leader leader, Point first_nonzero) {
        allowed.clear();
        cell = leader.cell;
        const auto p = leader.point;
        add_images(p);
        if (leader.reflection) add_images({-p.y, -p.x});
        if (old.size() == 8) {
            add_images({-p.x, -p.y});
            add_images({p.y, p.x});
        }
        if (old.size() == 16) {
            add_images({first_nonzero.x - p.x, first_nonzero.y - p.y});
            add_images({first_nonzero.x + p.y, first_nonzero.y + p.x});
        }
        // The reflected H2 midpoint choices are outside the leader's orbit.
        const Point other{p.x, mod(p.y + unit / 2)};
        for (const auto a : allowed)
            if (std::abs(a.x - other.x) <= 8 && std::abs(a.y - other.y) <= 8)
                throw std::runtime_error("transverse tie unresolved at insertion " +
                                         std::to_string(old.size() + 1));
        error = 4 * static_cast<Int>(old.size());
        upper = evaluate(p.x, p.y) + error;
        nodes = 0;
        const auto side = unit / mesh;
        for (int i = 0; i < mesh / 8; ++i) {
            for (int j = 0; j < mesh; ++j) {
                cover(i * side, j * side, side, coarse[i][j], coarse[i + 1][j],
                      coarse[i][j + 1], coarse[i + 1][j + 1]);
            }
        }
        std::cout << old.size() + 1 << ',' << nodes << '\n';
    }

private:
    static constexpr int mesh = 64;
    const int bits;
    const Int unit, eighth;
    std::array<std::array<Int, mesh + 1>, mesh / 8 + 1> coarse{};
    std::vector<Point> old, allowed;
    Int upper{}, error{}, cell{}, nodes{};

    Int mod(Int t) const { return t & (unit - 1); }

    Int factor(Int u) const {
        const Int t = mod(u) - unit / 2;
        return (static_cast<Wide>(t) * t >> bits) + unit / 4;
    }

    Int term(Int x, Int y, Point p) const {
        return static_cast<Wide>(factor(x - p.x)) * factor(y - p.y) >> bits;
    }

    Int evaluate(Int x, Int y) const {
        Int sum = 0;
        for (auto p : old) sum += term(x, y, p);
        return sum;
    }

    void add_images(Point p) {
        for (int j = 0; j < 8; ++j) {
            const Int x = mod(p.x + j * eighth), y = mod(p.y + 5 * j * eighth);
            for (const Int dx : {-unit, Int{0}}) {
                for (const Int dy : {-unit, Int{0}, unit}) {
                    if (x + dx + cell >= 0 && x + dx - cell <= eighth &&
                        y + dy + cell >= 0 && y + dy - cell <= unit)
                        allowed.push_back({x + dx, y + dy});
                }
            }
        }
    }

    void cover(Int x, Int y, Int side, Int a, Int b, Int c, Int d) {
        ++nodes;
        const Wide denom = 4 * static_cast<Wide>(unit);
        const Int loss = (old.size() * static_cast<Wide>(side) * side + denom - 1) / denom;
        if (std::min({a, b, c, d}) - loss - error > upper) return;
        for (const auto p : allowed)
            if (p.x - cell <= x && x + side <= p.x + cell &&
                p.y - cell <= y && y + side <= p.y + cell)
                return;
        if (side <= 2)
            throw std::runtime_error("unresolved square at insertion " +
                                     std::to_string(old.size() + 1) + " x=" +
                                     std::to_string(x) + " y=" + std::to_string(y));
        const Int h = side / 2;
        const Int lo = evaluate(x + h, y), left = evaluate(x, y + h);
        const Int center = evaluate(x + h, y + h);
        const Int hi = evaluate(x + h, y + side), right = evaluate(x + side, y + h);
        cover(x, y, h, a, lo, left, center);
        cover(x + h, y, h, lo, b, center, right);
        cover(x, y + h, h, left, center, c, hi);
        cover(x + h, y + h, h, center, right, hi, d);
    }
};

int main() {
    int bits, count;
    if (!(std::cin >> bits >> count) || bits < 12 || bits > 50 || count < 1 || count > 1024)
        throw std::runtime_error("invalid certificate header");
    Certificate cert(bits);
    Leader leader{};
    Point first_nonzero{0, 0};
    std::cout << "n,boxes\n";
    for (int i = 0; i < count; ++i) {
        if (!(std::cin >> leader.point.x >> leader.point.y >> leader.cell >> leader.reflection))
            throw std::runtime_error("truncated certificate");
        if (i) cert.verify(leader, first_nonzero);
        if (i == 1) first_nonzero = leader.point;
        cert.add(leader.point);
    }
}
