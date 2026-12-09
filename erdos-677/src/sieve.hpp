#ifndef ERDOS_677_SIEVE_HPP
#define ERDOS_677_SIEVE_HPP

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <deque>
#include <errno.h>
#include <fcntl.h>
#include <fstream>
#include <iomanip>
#include <limits>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <utility>
#include <vector>

namespace erdos677 {

// ============================================================================
// 128-bit SplitMix64 Zobrist Hashing
// ============================================================================

struct Hash128 {
    std::uint64_t h1 = 0;
    std::uint64_t h2 = 0;

    constexpr bool operator==(const Hash128& other) const noexcept {
        return h1 == other.h1 && h2 == other.h2;
    }

    constexpr Hash128& operator^=(const Hash128& other) noexcept {
        h1 ^= other.h1;
        h2 ^= other.h2;
        return *this;
    }
};

constexpr std::uint64_t splitmix64(std::uint64_t x) noexcept {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline Hash128 zobrist_pp(std::uint64_t p, std::uint32_t exp) noexcept {
    const std::uint64_t mp = splitmix64(p);
    const std::uint64_t me = splitmix64(static_cast<std::uint64_t>(exp) * 0xd6e8feb86659fd93ULL + 0x9e3779b97f4a7c15ULL);
    return Hash128{
        splitmix64(mp ^ me ^ 0x243f6a8885a308d3ULL),
        splitmix64((mp + 0x13198a2e03707344ULL) ^ (me * 0xa4093822299f31d0ULL + 1ULL))
    };
}

inline std::uint64_t mix_hash128(std::uint64_t h1, std::uint64_t h2) noexcept {
    return splitmix64(h1 ^ splitmix64(h2 + 0x9e3779b97f4a7c15ULL));
}

// ============================================================================
// Overflow-Safe 64-bit Arithmetic, Primality & Factorization
// ============================================================================

inline std::uint64_t isqrt_u64(std::uint64_t n) noexcept {
    if (n < 2) {
        return n;
    }
    std::uint64_t x = static_cast<std::uint64_t>(std::sqrt(static_cast<double>(n)));
    while (x > 0 && static_cast<unsigned __int128>(x) * x > n) {
        --x;
    }
    while (static_cast<unsigned __int128>(x + 1) * (x + 1) <= n) {
        ++x;
    }
    return x;
}

inline std::uint64_t mul_mod_u64(std::uint64_t a, std::uint64_t b, std::uint64_t mod) noexcept {
    return static_cast<std::uint64_t>(
        (static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b)) % mod);
}

inline std::uint64_t pow_mod_u64(std::uint64_t base, std::uint64_t exp, std::uint64_t mod) noexcept {
    std::uint64_t res = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) {
            res = mul_mod_u64(res, base, mod);
        }
        base = mul_mod_u64(base, base, mod);
        exp >>= 1;
    }
    return res;
}

inline std::uint64_t gcd_u64(std::uint64_t a, std::uint64_t b) noexcept {
    while (b != 0) {
        std::uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

// Deterministic Miller-Rabin for all 64-bit unsigned integers (Sinclair 2011).
inline bool is_prime_u64(std::uint64_t n) noexcept {
    if (n < 2) {
        return false;
    }
    static constexpr std::array<std::uint64_t, 12> kSmallPrimes = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37
    };
    for (std::uint64_t p : kSmallPrimes) {
        if (n == p) {
            return true;
        }
        if (n % p == 0) {
            return false;
        }
    }
    if (n < 41ULL * 41ULL) {
        return true;
    }

    std::uint64_t d = n - 1;
    int s = 0;
    while ((d & 1ULL) == 0) {
        d >>= 1;
        ++s;
    }

    static constexpr std::array<std::uint64_t, 7> kBases = {
        2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL
    };
    for (std::uint64_t a : kBases) {
        if (a % n == 0) {
            continue;
        }
        std::uint64_t x = pow_mod_u64(a, d, n);
        if (x == 1 || x == n - 1) {
            continue;
        }
        bool witness = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod_u64(x, x, n);
            if (x == n - 1) {
                witness = false;
                break;
            }
        }
        if (witness) {
            return false;
        }
    }
    return true;
}

inline int pow_cmp_u64(std::uint64_t mid, std::uint32_t e, std::uint64_t cur) noexcept {
    std::uint64_t acc = 1;
    for (std::uint32_t i = 0; i < e; ++i) {
        if (acc > cur / mid) {
            return 1;
        }
        acc *= mid;
    }
    if (acc < cur) {
        return -1;
    }
    if (acc > cur) {
        return 1;
    }
    return 0;
}

inline bool exact_eth_root_u64(std::uint64_t cur, std::uint32_t e, std::uint64_t& root_out) noexcept {
    if (e == 2) {
        std::uint64_t r = isqrt_u64(cur);
        if (static_cast<unsigned __int128>(r) * r == cur) {
            root_out = r;
            return true;
        }
        return false;
    }
    std::uint64_t lo = 2;
    std::uint64_t hi = isqrt_u64(cur);
    while (lo <= hi) {
        std::uint64_t mid = lo + ((hi - lo) >> 1);
        int cmp = pow_cmp_u64(mid, e, cur);
        if (cmp == 0) {
            root_out = mid;
            return true;
        }
        if (cmp < 0) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return false;
}

// Fast exact check: returns true iff n = p^alpha for some prime p and alpha >= 1 (omega(n) == 1).
inline bool is_prime_power_u64(std::uint64_t n) noexcept {
    if (n < 2) {
        return false;
    }
    static constexpr std::array<std::uint64_t, 16> kSmallPrimes = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53
    };
    for (std::uint64_t p : kSmallPrimes) {
        if (n % p == 0) {
            std::uint64_t rem = n / p;
            while (rem % p == 0) {
                rem /= p;
            }
            return rem == 1;
        }
        if (p * p > n) {
            return true; // n > 1 has no prime factor <= sqrt(n)
        }
    }
    if (is_prime_u64(n)) {
        return true;
    }
    // Every prime factor of n is >= 59, and 59^11 > 2^64, so only prime exponents {2, 3, 5, 7} can reduce n.
    std::uint64_t cur = n;
    static constexpr std::array<std::uint32_t, 4> kExps = {2, 3, 5, 7};
    for (std::uint32_t e : kExps) {
        std::uint64_t root = 0;
        while (cur >= 3481ULL && exact_eth_root_u64(cur, e, root)) {
            cur = root;
        }
    }
    return is_prime_u64(cur);
}

inline std::uint64_t pollard_rho_u64(std::uint64_t n) noexcept {
    if ((n & 1ULL) == 0) {
        return 2;
    }
    for (std::uint64_t c = 1; c < n; ++c) {
        std::uint64_t y = 2;
        std::uint64_t m = 128;
        std::uint64_t g = 1;
        std::uint64_t r = 1;
        std::uint64_t q = 1;
        std::uint64_t x = y;
        std::uint64_t ys = y;
        auto f = [n, c](std::uint64_t v) noexcept {
            std::uint64_t sq = mul_mod_u64(v, v, n);
            return (sq + c) % n;
        };
        while (g == 1) {
            x = y;
            for (std::uint64_t i = 0; i < r; ++i) {
                y = f(y);
            }
            std::uint64_t k = 0;
            while (k < r && g == 1) {
                ys = y;
                std::uint64_t step = std::min(m, r - k);
                for (std::uint64_t i = 0; i < step; ++i) {
                    y = f(y);
                    std::uint64_t diff = (x >= y) ? (x - y) : (y - x);
                    q = mul_mod_u64(q, diff, n);
                }
                g = gcd_u64(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = f(ys);
                std::uint64_t diff = (x >= ys) ? (x - ys) : (ys - x);
                g = gcd_u64(diff, n);
            } while (g == 1);
        }
        if (g > 1 && g < n) {
            return g;
        }
    }
    return n;
}

struct PrimeExp {
    std::uint64_t p = 0;
    std::uint32_t e = 0;
};

inline void factorize_u64(
    std::uint64_t n,
    const std::vector<std::uint32_t>& small_primes,
    std::vector<PrimeExp>& out) {
    out.clear();
    if (n <= 1) {
        return;
    }
    std::uint64_t rem = n;
    for (std::uint32_t p32 : small_primes) {
        std::uint64_t p = p32;
        if (p * p > rem) {
            break;
        }
        if (rem % p == 0) {
            std::uint32_t cnt = 0;
            do {
                rem /= p;
                ++cnt;
            } while (rem % p == 0);
            out.push_back(PrimeExp{p, cnt});
        }
    }
    if (rem > 1) {
        std::vector<std::uint64_t> stack;
        stack.push_back(rem);
        while (!stack.empty()) {
            std::uint64_t cur = stack.back();
            stack.pop_back();
            if (cur <= 1) {
                continue;
            }
            if (is_prime_u64(cur)) {
                bool found = false;
                for (auto& pe : out) {
                    if (pe.p == cur) {
                        ++pe.e;
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    out.push_back(PrimeExp{cur, 1});
                }
            } else {
                std::uint64_t d = pollard_rho_u64(cur);
                stack.push_back(d);
                stack.push_back(cur / d);
            }
        }
    }
    std::sort(out.begin(), out.end(), [](const PrimeExp& a, const PrimeExp& b) {
        return a.p < b.p;
    });
}

inline std::vector<PrimeExp> window_valuation_vector(
    std::uint64_t n,
    std::uint32_t k,
    const std::vector<std::uint32_t>& small_primes) {
    std::vector<PrimeExp> merged;
    std::vector<PrimeExp> tmp;
    for (std::uint32_t j = 1; j <= k; ++j) {
        factorize_u64(n + j, small_primes, tmp);
        for (const auto& pe : tmp) {
            bool updated = false;
            for (auto& m : merged) {
                if (m.p == pe.p) {
                    if (pe.e > m.e) {
                        m.e = pe.e;
                    }
                    updated = true;
                    break;
                }
            }
            if (!updated) {
                merged.push_back(pe);
            }
        }
    }
    std::sort(merged.begin(), merged.end(), [](const PrimeExp& a, const PrimeExp& b) {
        return a.p < b.p;
    });
    return merged;
}

inline bool valuation_vectors_equal(
    const std::vector<PrimeExp>& a,
    const std::vector<PrimeExp>& b) noexcept {
    if (a.size() != b.size()) {
        return false;
    }
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (a[i].p != b[i].p || a[i].e != b[i].e) {
            return false;
        }
    }
    return true;
}

// ============================================================================
// Prime Sieve & Segmented Window Factorizer
// ============================================================================

inline std::vector<std::uint32_t> sieve_primes(std::uint64_t limit) {
    std::vector<std::uint32_t> primes;
    if (limit < 2) {
        return primes;
    }
    primes.push_back(2);
    if (limit == 2) {
        return primes;
    }
    std::size_t odd_count = static_cast<std::size_t>((limit - 1) / 2);
    std::vector<std::uint8_t> is_comp(odd_count, 0);
    std::uint64_t r = isqrt_u64(limit);
    for (std::uint64_t i = 0; (2 * i + 3) <= r; ++i) {
        if (!is_comp[i]) {
            std::uint64_t p = 2 * i + 3;
            std::uint64_t start = (p * p - 3) / 2;
            for (std::uint64_t j = start; j < odd_count; j += p) {
                is_comp[j] = 1;
            }
        }
    }
    for (std::uint64_t i = 0; i < odd_count; ++i) {
        if (!is_comp[i]) {
            primes.push_back(static_cast<std::uint32_t>(2 * i + 3));
        }
    }
    return primes;
}

// Precomputed prime-power bounds for Lemma 1 ((k-1)! prime exponents).
struct WindowModel {
    std::uint32_t k = 0;
    std::vector<std::uint32_t> small_primes;   // primes p <= k - 1
    std::vector<std::uint32_t> fact_vp;        // v_p((k - 1)!)
    std::vector<double> log_p;                 // std::log(p)
    std::vector<std::int32_t> prime_to_idx;    // dynamically sized O(1) lookup for p <= k - 1

    explicit WindowModel(std::uint32_t width)
        : k(width), prime_to_idx(width, -1) {
        auto primes = sieve_primes(width > 1 ? width - 1 : 0);
        for (std::uint32_t p : primes) {
            std::int32_t idx = static_cast<std::int32_t>(small_primes.size());
            small_primes.push_back(p);
            if (p < prime_to_idx.size()) {
                prime_to_idx[p] = idx;
            }
            std::uint32_t vp = 0;
            std::uint64_t pp = p;
            while (pp <= width - 1) {
                vp += static_cast<std::uint32_t>((width - 1) / pp);
                if (pp > (width - 1) / p) {
                    break;
                }
                pp *= p;
            }
            fact_vp.push_back(vp);
            log_p.push_back(std::log(static_cast<double>(p)));
        }
    }

    std::int32_t index_of_small_prime(std::uint64_t p) const noexcept {
        if (p < prime_to_idx.size()) {
            return prime_to_idx[p];
        }
        return -1;
    }
};

// Computes exact m_max(n, k) without 64-bit factorial overflow.
// Sets d_equals_factorial = true iff D(n, k) == (k - 1)!.
inline std::uint64_t compute_m_max(
    const WindowModel& model,
    const std::vector<std::uint32_t>& sum_v,
    const std::vector<std::uint8_t>& max_e,
    double sum_ln,
    bool& d_equals_factorial) noexcept {
    double delta_log = 0.0;
    bool all_equal = true;
    const std::size_t sp_count = model.small_primes.size();
    for (std::size_t i = 0; i < sp_count; ++i) {
        std::uint32_t vp_d = sum_v[i] - static_cast<std::uint32_t>(max_e[i]);
        std::uint32_t vp_f = model.fact_vp[i];
        if (vp_d < vp_f) {
            all_equal = false;
            delta_log += static_cast<double>(vp_f - vp_d) * model.log_p[i];
        }
    }
    d_equals_factorial = all_equal;
    if (all_equal) {
        return 0;
    }
    double arg = (delta_log + sum_ln) / static_cast<double>(model.k);
    double val = std::floor(std::exp(arg));
    if (val >= 1.84e19) {
        return std::numeric_limits<std::uint64_t>::max();
    }
    return static_cast<std::uint64_t>(val) + 2ULL;
}

// Cache-friendly segmented sieve factorization buffer for integers in [seg_lo, seg_hi).
// Note: each element x < 2^64 has at most 15 prime factors <= sqrt(x), and at most 1 leftover prime > sqrt(x).
struct SegmentedFactorBuffer {
    static constexpr std::size_t kMaxSmallFac = 15;

    std::uint64_t seg_lo = 0;
    std::uint64_t seg_hi = 0;
    std::size_t len = 0;

    std::vector<std::uint64_t> rem;
    std::vector<std::uint8_t> cnt;
    std::vector<std::uint32_t> packed_pe; // stride kMaxSmallFac: (prime_idx << 6) | exp
    std::vector<double> logs;

    void resize(std::size_t max_len) {
        rem.resize(max_len);
        cnt.resize(max_len);
        packed_pe.resize(max_len * kMaxSmallFac);
        logs.resize(max_len);
    }

    void factor_range(
        std::uint64_t lo,
        std::uint64_t hi,
        const std::vector<std::uint32_t>& base_primes) {
        seg_lo = lo;
        seg_hi = hi;
        len = static_cast<std::size_t>(hi - lo);
        for (std::size_t i = 0; i < len; ++i) {
            std::uint64_t x = lo + i;
            rem[i] = x;
            cnt[i] = 0;
            logs[i] = std::log(static_cast<double>(x));
        }
        if (len == 0 || hi <= 2) {
            return;
        }
        const std::uint64_t max_x = hi - 1;
        const std::uint64_t limit_p = isqrt_u64(max_x);
        const std::size_t num_bp = base_primes.size();
        for (std::size_t p_idx = 0; p_idx < num_bp; ++p_idx) {
            std::uint64_t p = base_primes[p_idx];
            if (p > limit_p) {
                break;
            }
            std::uint64_t start = ((lo + p - 1) / p) * p;
            if (start == 0) {
                start = p;
            }
            std::size_t idx = static_cast<std::size_t>(start - lo);
            for (; idx < len; idx += static_cast<std::size_t>(p)) {
                std::uint64_t r = rem[idx];
                if (r % p == 0) {
                    std::uint32_t e = 0;
                    do {
                        r /= p;
                        ++e;
                    } while (r % p == 0);
                    rem[idx] = r;
                    std::uint8_t c = cnt[idx];
                    packed_pe[idx * kMaxSmallFac + c] =
                        (static_cast<std::uint32_t>(p_idx) << 6) | (e & 0x3FU);
                    cnt[idx] = static_cast<std::uint8_t>(c + 1);
                }
            }
        }
    }

    bool is_prime_power(std::size_t idx) const noexcept {
        const std::uint8_t c = cnt[idx];
        const std::uint64_t r = rem[idx];
        return (c == 1 && r == 1) || (c == 0 && r > 1);
    }

    template <typename Callback>
    void for_each_prime_power(
        std::size_t idx,
        const std::vector<std::uint32_t>& base_primes,
        Callback&& cb) const {
        const std::uint8_t c = cnt[idx];
        const std::size_t base = idx * kMaxSmallFac;
        for (std::uint8_t i = 0; i < c; ++i) {
            std::uint32_t packed = packed_pe[base + i];
            std::uint64_t p = base_primes[packed >> 6];
            std::uint32_t e = packed & 0x3FU;
            cb(p, e);
        }
        const std::uint64_t r = rem[idx];
        if (r > 1) {
            cb(r, 1U);
        }
    }
};

// ============================================================================
// Atomic File I/O & External Verifier Subprocess Integration
// ============================================================================

inline bool atomic_write_file(const std::string& path, const std::string& data, std::string& err_msg) {
    std::string tmp_path = path + ".tmp." + std::to_string(static_cast<long>(::getpid()));
    int fd = ::open(tmp_path.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        err_msg = "open failed for " + tmp_path + ": " + std::strerror(errno);
        return false;
    }

    std::size_t offset = 0;
    const std::size_t total = data.size();
    while (offset < total) {
        ssize_t written = ::write(fd, data.data() + offset, total - offset);
        if (written < 0) {
            if (errno == EINTR) {
                continue;
            }
            err_msg = "write failed for " + tmp_path + ": " + std::strerror(errno);
            ::close(fd);
            ::unlink(tmp_path.c_str());
            return false;
        }
        offset += static_cast<std::size_t>(written);
    }

    if (::fsync(fd) != 0) {
        err_msg = "fsync failed for " + tmp_path + ": " + std::strerror(errno);
        ::close(fd);
        ::unlink(tmp_path.c_str());
        return false;
    }

    if (::close(fd) != 0) {
        err_msg = "close failed for " + tmp_path + ": " + std::strerror(errno);
        ::unlink(tmp_path.c_str());
        return false;
    }

    if (::rename(tmp_path.c_str(), path.c_str()) != 0) {
        err_msg = "rename failed for " + tmp_path + " -> " + path + ": " + std::strerror(errno);
        ::unlink(tmp_path.c_str());
        return false;
    }

    return true;
}

inline std::string current_utc_iso8601() {
    std::time_t now = std::time(nullptr);
    std::tm tm_utc{};
    ::gmtime_r(&now, &tm_utc);
    char buf[32];
    std::snprintf(
        buf,
        sizeof(buf),
        "%04d-%02d-%02dT%02d:%02d:%02dZ",
        tm_utc.tm_year + 1900,
        tm_utc.tm_mon + 1,
        tm_utc.tm_mday,
        tm_utc.tm_hour,
        tm_utc.tm_min,
        tm_utc.tm_sec);
    return std::string(buf);
}

inline bool run_python_subprocess(const std::vector<std::string>& args) {
    pid_t pid = ::fork();
    if (pid < 0) {
        return false;
    }
    if (pid == 0) {
        int devnull = ::open("/dev/null", O_WRONLY);
        if (devnull >= 0) {
            ::dup2(devnull, STDOUT_FILENO);
            ::close(devnull);
        }
        std::vector<std::string> owned = args;
        std::vector<char*> argv;
        argv.reserve(owned.size() + 2);
        std::string py = "python3";
        argv.push_back(py.data());
        for (auto& s : owned) {
            argv.push_back(s.data());
        }
        argv.push_back(nullptr);
        ::execvp(py.c_str(), argv.data());
        ::_exit(127);
    }

    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return false;
        }
    }
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

inline bool invoke_python_verifier(
    const std::string& verifier_script,
    std::uint64_t n,
    std::uint64_t m,
    std::uint32_t k,
    bool allow_overlap_for_testing,
    bool allow_small_k_for_testing) {
    std::vector<std::string> args = {
        verifier_script,
        std::to_string(n),
        std::to_string(m),
        std::to_string(k),
    };
    if (allow_overlap_for_testing) {
        args.emplace_back("--allow-overlap-for-testing");
    }
    if (allow_small_k_for_testing) {
        args.emplace_back("--allow-small-k-for-testing");
    }
    return run_python_subprocess(args);
}

inline bool invoke_varlen_verifier(
    const std::string& verifier_script,
    std::uint64_t n,
    std::uint32_t k,
    std::uint64_t m,
    std::uint32_t l) {
    std::vector<std::string> args = {
        verifier_script,
        std::to_string(n),
        std::to_string(k),
        std::to_string(m),
        std::to_string(l),
    };
    return run_python_subprocess(args);
}

inline bool write_counterexample_json(
    const std::string& out_path,
    std::uint64_t n,
    std::uint64_t m,
    std::uint32_t k,
    const std::string& engine_name,
    const std::string& verifier_path,
    bool allow_overlap_for_testing,
    std::string& err_msg) {
    std::string json = "{\n";
    json += "  \"n\": " + std::to_string(n) + ",\n";
    json += "  \"m\": " + std::to_string(m) + ",\n";
    json += "  \"k\": " + std::to_string(k) + ",\n";
    json += "  \"engine\": \"" + engine_name + "\",\n";
    json += "  \"verifier\": \"" + verifier_path + "\",\n";
    json += "  \"allow_overlap_for_testing\": " + std::string(allow_overlap_for_testing ? "true" : "false") + ",\n";
    json += "  \"timestamp_utc\": \"" + current_utc_iso8601() + "\"\n";
    json += "}\n";
    return atomic_write_file(out_path, json, err_msg);
}

inline std::uint64_t get_max_rss_bytes() noexcept {
    struct rusage ru{};
    if (::getrusage(RUSAGE_SELF, &ru) != 0) {
        return 0;
    }
#ifdef __APPLE__
    return static_cast<std::uint64_t>(ru.ru_maxrss);
#else
    return static_cast<std::uint64_t>(ru.ru_maxrss) * 1024ULL;
#endif
}

inline bool append_frontier_csv_row(
    const std::string& csv_path,
    const std::string& engine_name,
    std::uint32_t k,
    std::uint64_t n_start,
    std::uint64_t n_end,
    std::int64_t n_certified_unbounded_m,
    std::uint64_t windows_checked,
    std::uint64_t pruned_lemma1,
    std::uint64_t pruned_lemma3,
    std::uint64_t surviving_lower_windows,
    std::uint64_t upper_rejected_lemma2,
    std::uint64_t candidates_or_hits,
    std::uint64_t verified_collisions,
    double elapsed_sec,
    std::uint64_t max_rss_bytes,
    const std::string& checkpoint_file) {
    struct stat st{};
    const bool need_header = (::stat(csv_path.c_str(), &st) != 0 || st.st_size == 0);
    std::ofstream ofs(csv_path, std::ios::app);
    if (!ofs.is_open()) {
        return false;
    }
    if (need_header) {
        ofs << "engine,k,n_start,n_end,n_certified_unbounded_m,windows_checked,"
            << "pruned_lemma1,pruned_lemma3,pruned_l1_l3_pct,surviving_lower_windows,"
            << "surviving_rate_pct,upper_rejected_lemma2,rej_l2_pct,candidates_or_hits,"
            << "verified_collisions,elapsed_sec,throughput_win_per_sec,max_rss_bytes,checkpoint_file\n";
    }
    const double pruned_pct = windows_checked > 0
        ? (100.0 * static_cast<double>(pruned_lemma1 + pruned_lemma3) / static_cast<double>(windows_checked))
        : 0.0;
    const double surv_pct = windows_checked > 0
        ? (100.0 * static_cast<double>(surviving_lower_windows) / static_cast<double>(windows_checked))
        : 0.0;
    const double l2_denom = (engine_name == "engine_b_stride")
        ? static_cast<double>(candidates_or_hits)
        : static_cast<double>(windows_checked);
    const double l2_pct = l2_denom > 0.0
        ? (100.0 * static_cast<double>(upper_rejected_lemma2) / l2_denom)
        : 0.0;
    const double tput = elapsed_sec > 0.0
        ? (static_cast<double>(windows_checked) / elapsed_sec)
        : 0.0;

    ofs << engine_name << ","
        << k << ","
        << n_start << ","
        << n_end << ","
        << n_certified_unbounded_m << ","
        << windows_checked << ","
        << pruned_lemma1 << ","
        << pruned_lemma3 << ","
        << std::fixed << std::setprecision(4) << pruned_pct << ","
        << surviving_lower_windows << ","
        << std::fixed << std::setprecision(4) << surv_pct << ","
        << upper_rejected_lemma2 << ","
        << std::fixed << std::setprecision(4) << l2_pct << ","
        << candidates_or_hits << ","
        << verified_collisions << ","
        << std::fixed << std::setprecision(6) << elapsed_sec << ","
        << std::fixed << std::setprecision(1) << tput << ","
        << max_rss_bytes << ","
        << checkpoint_file << "\n";
    return ofs.good();
}

} // namespace erdos677

#endif // ERDOS_677_SIEVE_HPP
