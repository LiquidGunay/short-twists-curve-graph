// Exclude short-intersection diagrams using essential curves crossing the seam.
// Compile as a separate C++17 executable. See paper/progressive-bounds.tex.
#define CURVE_CENSUS_LIBRARY
#include "certify_lower.cpp"
#include <limits>
#include <set>
#include <sstream>

using Matrix = std::array<std::array<int, 4>, 4>;

struct Corner {
    int position, vertex;
};

class SeamShortcuts {
    const Chart &chart;
    const int n;
    Twelve side{}, first{};
    std::array<std::vector<Corner>, 2> corners;
    Matrix distance{};
    List continuation;
    std::array<List, 4> to_corner;
    std::vector<Count> covered;
    std::vector<std::pair<int, int>> cuts;

    int mod(int j) const { return j < 0 ? j + n : (j >= n ? j - n : j); }
    int index(int port, int along) const {
        return n * side[port] + mod(first[port] + (side[port] ? -along : along));
    }
    void segment(int lo, int hi) {
        int a = lo / 64, b = hi / 64;
        Count left = ~Count(0) << (lo % 64), right = ~Count(0) >> (63 - hi % 64);
        if (a == b) {
            covered[a] |= left & right;
            return;
        }
        covered[a] |= left;
        for (int j = a + 1; j < b; ++j)
            covered[j] = ~Count(0);
        covered[b] |= right;
    }
    void around(int center, int radius) {
        if (2 * radius + 1 >= n) {
            segment(0, n - 1);
            return;
        }
        int lo = center - radius, hi = center + radius;
        if (lo < 0) {
            segment(0, hi);
            segment(n + lo, n - 1);
        } else if (hi >= n) {
            segment(lo, n - 1);
            segment(0, hi - n);
        } else
            segment(lo, hi);
    }

  public:
    SeamShortcuts(const Chart &c, int size, const List &lower = {0, 0, 0, 4, 12, 40, 132, 0})
        : chart(c), n(size), continuation(2 * size), covered((size + 63) / 64) {
        for (auto &v : to_corner)
            v.resize(2 * n);
        const int target = lower.size() - 1;
        // A walk with fewer than lower[d+1] and lower[target-d]
        // intersections gives distances at most d and target-1-d.
        for (int d = 2; d <= target - 3; ++d)
            cuts.emplace_back(lower[d + 1], lower[target - d]);
    }

    void mark_one(const Six &width) {
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                distance[i][j] = i == j ? 0 : 2 * n + 1;
        for (int p = 0; p < 12; ++p) {
            int q = chart.scheme.other[p], w = width[chart.scheme.band[p]];
            int &d = distance[p / 3][q / 3];
            d = std::min(d, w);
        }
        for (int k = 0; k < 4; ++k)
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    distance[i][j] = std::min(distance[i][j], distance[i][k] + distance[k][j]);
        for (int circle = 0; circle < 2; ++circle) {
            corners[circle].clear();
            int offset = 0;
            for (int p : chart.circles[circle]) {
                side[p] = circle;
                first[p] = mod(circle ? n - offset : offset);
                corners[circle].push_back({first[p], p / 3});
                offset += width[chart.scheme.band[p]];
            }
            if (offset != n)
                throw std::runtime_error("unbalanced band ends");
        }
        std::fill(covered.begin(), covered.end(), 0);
        for (Corner a : corners[0])
            for (Corner b : corners[1]) {
                int radius = cuts.front().second - 1 - distance[a.vertex][b.vertex];
                if (radius >= 0)
                    around(mod(b.position - a.position), radius);
            }
    }
    bool one(int shift) const { return (covered[shift / 64] >> (shift % 64)) & 1; }

    void prepare_rays(const Six &width) {
        for (int p = 0; p < 12; ++p) {
            int q = chart.scheme.other[p], w = width[chart.scheme.band[p]];
            if (p > q || !w)
                continue;
            for (int k = 0; k <= w; ++k) {
                int a = index(p, k), b = index(q, w - k);
                continuation[a] = b;
                continuation[b] = a;
                for (int v = 0; v < 4; ++v) {
                    int cost = std::min(distance[v][p / 3] + k, distance[v][q / 3] + w - k);
                    to_corner[v][a] = to_corner[v][b] = cost;
                }
            }
        }
    }

    // Start at a polygon corner, cross the seam and use a rectangle to
    // continue without crossing the second curve. After k seams close by
    // a shortest dual-graph path in the cut surface. Nonzero signed seam
    // crossings guarantee an essential component after oriented smoothing.
    bool ray(int shift) const {
        for (int circle = 0; circle < 2; ++circle)
            for (Corner start : corners[circle]) {
                int gap = n * circle + start.position, algebraic = 0;
                unsigned stage = 0;
                for (int k = 1; k < cuts.back().first; ++k) {
                    int landing;
                    if (gap < n) {
                        landing = n + mod(gap + shift);
                        ++algebraic;
                    } else {
                        landing = mod(gap - n - shift);
                        --algebraic;
                    }
                    while (k >= cuts[stage].first)
                        ++stage;
                    int cutoff = cuts[stage].second;
                    if (algebraic != 0 && to_corner[start.vertex][landing] < cutoff)
                        return true;
                    gap = continuation[landing];
                    if (gap == n * circle + start.position && algebraic == 0)
                        break;
                }
            }
        return false;
    }
};

std::vector<Six> edge_symmetries(const Chart &chart) {
    std::set<Six> result;
    std::array<int, 4> triangles = {0, 1, 2, 3};
    do {
        for (int direction : {1, -1})
            for (int turns = 0; turns < 81; ++turns) {
                Twelve perm;
                int v = turns;
                for (int t = 0; t < 4; ++t, v /= 3)
                    for (int s = 0; s < 3; ++s)
                        perm[3 * t + s] = 3 * triangles[t] + (v % 3 + direction * s + 3) % 3;
                bool valid = true;
                for (int p = 0; p < 12; ++p)
                    if (perm[chart.scheme.other[p]] != chart.scheme.other[perm[p]]) {
                        valid = false;
                        break;
                    }
                if (!valid)
                    continue;
                Six edges;
                for (int p = 0; p < 12; ++p)
                    edges[chart.scheme.band[p]] = chart.scheme.band[perm[p]];
                result.insert(edges);
            }
    } while (std::next_permutation(triangles.begin(), triangles.end()));
    return {result.begin(), result.end()};
}

struct Results {
    Count widths = 0, representatives = 0, one = 0, rays = 0, disconnected = 0, paths = 0,
          survivors = 0;
};

class SizeSieve {
    const Chart &chart;
    const int type, n, t, target;
    ShortPaths &paths;
    Results &totals;
    bool audit_only;
    std::vector<Six> symmetries;
    SeamShortcuts seams;
    Gluings gluing;
    List word, inverse;
    template <bool reduce = true>
    void examine(const Six &w) {
        for (unsigned mask : chart.masks)
            if (cost(mask, w) < t)
                return;
        if constexpr (reduce) {
            int stabilizer = 0;
            for (const Six &permutation : symmetries) {
                int e = 0;
                while (e < 6 && w[permutation[e]] == w[e])
                    ++e;
                if (e == 6)
                    ++stabilizer;
                else if (w[permutation[e]] < w[e])
                    return;
            }
            totals.widths += symmetries.size() / stabilizer;
        } else {
            ++totals.widths;
        }
        ++totals.representatives;
        seams.mark_one(w);
        bool ready = false, have_gluing = false;
        for (int s = 0; s < n; ++s) {
            if (seams.one(s)) {
                ++totals.one;
                continue;
            }
            if (!ready) {
                seams.prepare_rays(w);
                ready = true;
            }
            if (seams.ray(s)) {
                ++totals.rays;
                continue;
            }
            if (!have_gluing) {
                gluing.set_widths(w);
                have_gluing = true;
            }
            if (!gluing.read(s, word, inverse)) {
                ++totals.disconnected;
                continue;
            }
            if (!audit_only &&
                (paths.found(inverse, target - 1) || paths.found(word, target - 1))) {
                ++totals.paths;
                continue;
            }
            ++totals.survivors;
            if (!audit_only) {
                std::cout << "SURVIVOR " << n << " chart " << type << " widths";
                for (int a : w)
                    std::cout << " " << a;
                std::cout << " shift " << s << std::endl;
            }
        }
    }

  public:
    SizeSieve(const Chart &c, int chart_id, int size, ShortPaths &p, Results &r, bool only,
              const List &lower)
        : chart(c), type(chart_id), n(size), t(lower[lower.size() - 2]), target(lower.size() - 1),
          paths(p), totals(r), audit_only(only), symmetries(edge_symmetries(c)),
          seams(c, size, lower), gluing(c, size), inverse(size) {}
    void fixed(const Six &widths) { examine<false>(widths); }
    void run() {
        if (type == 2 || type == 4) {
            for (int c = 0; c <= (type == 2 ? (n - 2 * t) / 2 : 0); ++c)
                for (int l = t; l <= n - 2 * c - t; ++l) {
                    int r = n - 2 * c - l, min_a = std::max(0, t - 2 * c - r / 2);
                    for (int a = min_a; a <= l - min_a; ++a) {
                        int min_b = std::max(0, t - 2 * c - std::min(a, l - a));
                        for (int b = min_b; b <= r - min_b; ++b)
                            examine(type == 2 ? Six{a, l - a, c, c, b, r - b}
                                              : Six{a, 0, l - a, b, 0, r - b});
                    }
                }
        } else if (type == 1 && n % 2 == 0) {
            int half = n / 2, high = half - t;
            std::vector<std::array<int, 3>> triples;
            for (int a = 0; a <= high; ++a)
                for (int b = std::max(0, half - a - high); b <= std::min(high, half - a); ++b)
                    triples.push_back({a, b, half - a - b});
            for (auto u : triples)
                for (auto v : triples)
                    examine({u[0], u[1], u[2], v[0], v[1], v[2]});
        } else if (type == 5) {
            for (int a = t; a + 2 * t <= n; ++a)
                for (int b = t; a + b + t <= n; ++b)
                    examine({0, a, b, 0, 0, n - a - b});
        }
    }
};

int main(int argc, char **argv) {
    try {
        if (argc == 9 && std::string(argv[1]) == "widths-eight") {
            int type = std::stoi(argv[2]);
            if (type < 0 || type >= 6) throw std::runtime_error("expected chart 0..5");
            Six w;
            for (int i = 0; i < 6; ++i) {
                w[i] = std::stoi(argv[3+i]);
                if (w[i] < 0) throw std::runtime_error("negative band width");
            }
            long long size = std::accumulate(w.begin(), w.end(), 0LL);
            if (!size || size > std::numeric_limits<int>::max()/4)
                throw std::runtime_error("unsupported diagram size");
            int n = static_cast<int>(size);
            Circuits bank;
            Chart chart(triangulations[type],bank);
            for (const auto &circle : chart.circles) {
                int total = 0;
                for (int p : circle) total += w[chart.scheme.band[p]];
                if (total != n) throw std::runtime_error("unbalanced band ends");
            }
            const List lower{0,0,0,4,12,40,132,454,0};
            ShortPaths paths(bank,lower);
            Results r;
            SizeSieve(chart,type,n,paths,r,false,lower).fixed(w);
            Count circuit = r.representatives ? 0 : n;
            if (circuit+r.one+r.rays+r.disconnected+r.paths+r.survivors != Count(n))
                throw std::runtime_error("incomplete fixed-width row");
            std::cout << "WIDTH " << n << " circuit " << circuit << " one " << r.one
                << " rays " << r.rays << " disconnected " << r.disconnected
                << " paths " << r.paths << " survivors " << r.survivors << std::endl;
            return 0;
        }
        if (argc == 2 && std::string(argv[1]) == "short-seven") {
            Circuits bank;
            ShortPaths paths(bank, {0, 0, 0, 4, 12, 40, 132, 454, 0});
            std::string row;
            while (std::getline(std::cin, row)) {
                std::istringstream input(row);
                List word;
                int label;
                while (input >> label)
                    word.push_back(label);
                if (!input.eof() || word.empty())
                    throw std::runtime_error("expected a signed permutation on each input line");
                const int n = static_cast<int>(word.size());
                List inverse(n);
                for (int j = 0; j < n; ++j) {
                    label = word[j];
                    if (label == 0 || label < -n || label > n || inverse[std::abs(label)-1])
                        throw std::runtime_error("invalid signed permutation");
                    inverse[std::abs(label)-1] = label > 0 ? j+1 : -j-1;
                }
                std::cout << (paths.found(word,7) || paths.found(inverse,7)) << std::endl;
            }
            return 0;
        }
        if (argc == 10 && std::string(argv[1]) == "probe") {
            int type = std::stoi(argv[2]), shift = std::stoi(argv[9]);
            Six w;
            for (int e = 0; e < 6; ++e)
                w[e] = std::stoi(argv[e + 3]);
            int n = std::accumulate(w.begin(), w.end(), 0);
            if (type < 0 || type >= 6 || n < 264 || shift < 0 || shift >= n ||
                *std::min_element(w.begin(), w.end()) < 0)
                throw std::runtime_error("invalid probe");
            Circuits bank;
            Chart chart(triangulations[type], bank);
            SeamShortcuts seam(chart, n);
            seam.mark_one(w);
            seam.prepare_rays(w);
            Gluings g(chart, n);
            g.set_widths(w);
            List word, reverse(n);
            bool connected = g.read(shift, word, reverse);
            ShortPaths paths(bank, {0, 0, 0, 4, 12, 40, 132, 0});
            bool path = connected && (paths.found(reverse, 6) || paths.found(word, 6));
            std::cout << "PROBE " << n << " one " << seam.one(shift) << " ray " << seam.ray(shift)
                      << " connected " << connected << " path " << path << std::endl;
            return 0;
        }
        bool custom = argc > 1 && std::string(argv[1]) == "--next";
        if ((custom && argc < 8) || (!custom && (argc < 3 || argc > 4)))
            throw std::runtime_error("usage: seam_sieve FIRST LAST [seams-only], or --next FIRST "
                                     "LAST LOWER3 ... LOWERprevious,"
                                     " or probe CHART W0 W1 W2 W3 W4 W5 SHIFT, or short-seven");
        int first = std::stoi(argv[custom ? 2 : 1]), last = std::stoi(argv[custom ? 3 : 2]);
        List threshold = {0, 0, 0, 4, 12, 40, 132, 0};
        if (custom) {
            threshold = {0, 0, 0};
            for (int i = 4; i < argc; ++i) {
                int lower = std::stoi(argv[i]);
                if (lower <= threshold.back())
                    throw std::runtime_error("expected increasing proved lower bounds");
                threshold.push_back(lower);
            }
            threshold.push_back(0);
        }
        if (first < 2 * threshold[threshold.size() - 2] || first > last)
            throw std::runtime_error("expected twice the previous bound <= FIRST <= LAST");
        bool only = !custom && argc == 4;
        if (only && std::string(argv[3]) != "seams-only")
            throw std::runtime_error("expected seams-only");
        Circuits bank;
        ShortPaths paths(bank, threshold);
        for (int n = first; n <= last; ++n) {
            Results r;
            for (int j : {1, 2, 4, 5}) {
                Chart c(triangulations[j], bank);
                SizeSieve(c, j, n, paths, r, only, threshold).run();
            }
            if (r.one + r.rays + r.disconnected + r.paths + r.survivors != n * r.representatives)
                throw std::runtime_error("incomplete shift accounting");
            std::cout << "ROW " << n << " widths " << r.widths << " representatives "
                      << r.representatives << " one " << r.one << " rays " << r.rays
                      << " disconnected " << r.disconnected << " paths " << r.paths << " survivors "
                      << r.survivors << std::endl;
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << std::endl;
        return 1;
    }
    return 0;
}
