#include <cassert>
#include <cstdint>
#include <dlfcn.h>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

using FnCheck2Conn = int (*)(const std::uint64_t*, int, int*, std::uint64_t*);
using FnFindPaths = int (*)(const std::uint64_t*, int, int, int*);
using FnEvalEven = void (*)(const std::uint64_t*, int, int*, int*, int*, int*, int*);

struct OracleAPI {
    void* handle = nullptr;
    FnCheck2Conn check_2conn = nullptr;
    FnFindPaths find_paths = nullptr;
    FnEvalEven eval_even = nullptr;
};

OracleAPI load_api(const char* path) {
    OracleAPI api;
    api.handle = dlopen(path, RTLD_NOW);
    if (api.handle == nullptr) {
        std::cerr << "dlopen failed: " << dlerror() << "\n";
        std::exit(1);
    }
    api.check_2conn = reinterpret_cast<FnCheck2Conn>(dlsym(api.handle, "check_2connected_cut"));
    api.find_paths = reinterpret_cast<FnFindPaths>(dlsym(api.handle, "find_diverse_ham_paths"));
    api.eval_even = reinterpret_cast<FnEvalEven>(dlsym(api.handle, "eval_even_excess"));
    if (!api.check_2conn || !api.find_paths || !api.eval_even) {
        std::cerr << "dlsym failed\n";
        std::exit(1);
    }
    return api;
}

void run_builtin_tests(const OracleAPI& api) {
    // 1. C_5 test
    std::uint64_t c5[5] = {
        (1ULL << 1) | (1ULL << 4),
        (1ULL << 0) | (1ULL << 2),
        (1ULL << 1) | (1ULL << 3),
        (1ULL << 2) | (1ULL << 4),
        (1ULL << 3) | (1ULL << 0),
    };
    int art = -1;
    std::uint64_t comp_a = 0;
    assert(api.check_2conn(c5, 5, &art, &comp_a) == 1);
    int d1 = 0, d2 = 0, me = 0, se = 0, diam = 0;
    api.eval_even(c5, 5, &d1, &d2, &me, &se, &diam);
    assert(d1 == 2 && d2 == 2 && me == 3 && se == 0 && diam == 2);
    std::vector<int> paths(16 * 5);
    int cnt = api.find_paths(c5, 5, 16, paths.data());
    assert(cnt > 0);

    // 2. K_{2,4} non-traceable
    std::uint64_t k24[6] = {};
    for (int a = 0; a < 2; ++a) {
        for (int b = 2; b < 6; ++b) {
            k24[a] |= 1ULL << b;
            k24[b] |= 1ULL << a;
        }
    }
    assert(api.check_2conn(k24, 6, &art, &comp_a) == 1);
    api.eval_even(k24, 6, &d1, &d2, &me, &se, &diam);
    assert(d1 == 2 && d2 == 2 && me == 4 && diam == 2);
    std::vector<int> k24_paths(16 * 6);
    assert(api.find_paths(k24, 6, 16, k24_paths.data()) == 0);

    // 3. 1-connected graph (two triangles sharing vertex 2)
    std::uint64_t bow[5] = {
        (1ULL << 1) | (1ULL << 2),
        (1ULL << 0) | (1ULL << 2),
        (1ULL << 0) | (1ULL << 1) | (1ULL << 3) | (1ULL << 4),
        (1ULL << 2) | (1ULL << 4),
        (1ULL << 2) | (1ULL << 3),
    };
    assert(api.check_2conn(bow, 5, &art, &comp_a) == 0);
    assert(art == 2);
    assert(comp_a != 0ULL && ((comp_a >> art) & 1ULL) == 0ULL);

    // 4. n=26 branch-and-bound non-traceable test (S={0..5}, 8 components in V\S)
    std::uint64_t g26[26] = {};
    for (int u = 0; u < 6; ++u) {
        for (int v = u + 1; v < 6; ++v) {
            g26[u] |= 1ULL << v;
            g26[v] |= 1ULL << u;
        }
    }
    // 8 components in {6..25}: 7 singletons {6..12} + K_{13} on {13..25}
    for (int v = 6; v <= 12; ++v) {
        for (int s = 0; s < 6; ++s) {
            g26[v] |= 1ULL << s;
            g26[s] |= 1ULL << v;
        }
    }
    for (int u = 13; u < 26; ++u) {
        for (int v = u + 1; v < 26; ++v) {
            g26[u] |= 1ULL << v;
            g26[v] |= 1ULL << u;
        }
        g26[u] |= 1ULL << (u % 6);
        g26[u % 6] |= 1ULL << u;
    }
    assert(api.check_2conn(g26, 26, &art, &comp_a) == 1);
    std::vector<int> p26(16 * 26);
    assert(api.find_paths(g26, 26, 16, p26.data()) == 0);

    // 5. n=64 boundary test (C_64, must run with zero UBSan shift errors)
    std::uint64_t c64[64] = {};
    for (int i = 0; i < 64; ++i) {
        int nxt = (i + 1) % 64;
        int prv = (i + 63) % 64;
        c64[i] = (1ULL << nxt) | (1ULL << prv);
    }
    assert(api.check_2conn(c64, 64, &art, &comp_a) == 1);
    api.eval_even(c64, 64, &d1, &d2, &me, &se, &diam);
    assert(d1 == 2 && d2 == 2 && diam == 32 && me == 32);
    std::vector<int> p64(4 * 64);
    assert(api.find_paths(c64, 64, 4, p64.data()) >= 1);

    std::cout << "[ORACLE-ASAN PASSED] All C ABI + boundary tests (n=5..64) passed.\n";
}

void run_stdin_batch(const OracleAPI& api) {
    // Format per line: n mask_0 mask_1 ... mask_{n-1}
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) {
            continue;
        }
        std::istringstream iss(line);
        int n = 0;
        if (!(iss >> n) || n < 3 || n > 64) {
            std::cerr << "Invalid n in batch line\n";
            std::exit(2);
        }
        std::vector<std::uint64_t> masks(static_cast<std::size_t>(n));
        for (int i = 0; i < n; ++i) {
            iss >> masks[static_cast<std::size_t>(i)];
        }
        int art = -1;
        std::uint64_t comp_a = 0;
        int is2 = api.check_2conn(masks.data(), n, &art, &comp_a);
        int d1 = 0, d2 = 0, me = 0, se = 0, diam = 0;
        api.eval_even(masks.data(), n, &d1, &d2, &me, &se, &diam);
        std::vector<int> paths(static_cast<std::size_t>(16 * n));
        int np = api.find_paths(masks.data(), n, 16, paths.data());
        std::cout << is2 << " " << art << " " << comp_a << " "
                  << d1 << " " << d2 << " " << me << " " << se << " " << diam << " "
                  << (np > 0 ? 1 : 0) << "\n";
    }
}

}  // namespace

int main(int argc, char** argv) {
    const char* lib_path = "./build/liboracle189_asan.dylib";
    bool stdin_batch = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--lib" && i + 1 < argc) {
            lib_path = argv[++i];
        } else if (a == "--stdin-batch") {
            stdin_batch = true;
        }
    }
    OracleAPI api = load_api(lib_path);
    if (stdin_batch) {
        run_stdin_batch(api);
    } else {
        run_builtin_tests(api);
    }
    dlclose(api.handle);
    return 0;
}
