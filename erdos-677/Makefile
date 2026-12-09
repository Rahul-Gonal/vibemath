CXX := clang++
CXXFLAGS := -std=c++23 -O3 -march=native -Wall -Wextra -Werror -pthread
ASAN_FLAGS := -std=c++23 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -Wall -Wextra -Werror -pthread
PYTHON := python3

.PHONY: all asan test bench sweep-tier1 sweep-tier2 clean

all: engine_a engine_b engine_c

engine_a: src/engine_a_zobrist.cpp src/sieve.hpp
	$(CXX) $(CXXFLAGS) src/engine_a_zobrist.cpp -o engine_a

engine_b: src/engine_b_stride.cpp src/sieve.hpp
	$(CXX) $(CXXFLAGS) src/engine_b_stride.cpp -o engine_b

engine_c: src/engine_c_varlen.cpp src/sieve.hpp
	$(CXX) $(CXXFLAGS) src/engine_c_varlen.cpp -o engine_c

asan: build/engine_a_asan build/engine_b_asan build/engine_c_asan

build/engine_a_asan: src/engine_a_zobrist.cpp src/sieve.hpp
	@mkdir -p build
	$(CXX) $(ASAN_FLAGS) src/engine_a_zobrist.cpp -o build/engine_a_asan

build/engine_b_asan: src/engine_b_stride.cpp src/sieve.hpp
	@mkdir -p build
	$(CXX) $(ASAN_FLAGS) src/engine_b_stride.cpp -o build/engine_b_asan

build/engine_c_asan: src/engine_c_varlen.cpp src/sieve.hpp
	@mkdir -p build
	$(CXX) $(ASAN_FLAGS) src/engine_c_varlen.cpp -o build/engine_c_asan

test: all asan
	$(PYTHON) verifier/verify_677.py --self-test
	$(PYTHON) verifier/verify_varlen_677.py --self-test
	$(PYTHON) tests/test_suite.py

bench: all
	@mkdir -p results
	./engine_a --k-min 5 --k-max 40 --n-max 1000000 --checkpoint results/ckpt_bench_a.json
	for k in 5 6 7 8 9 10; do \
		./engine_b --k $$k --n-start 0 --n-end 10000000 --threads 8 --checkpoint results/ckpt_bench_b_k$$k.json; \
	done

sweep-tier1: all
	@mkdir -p results
	./engine_a --k-min 5 --k-max 40 --n-max 10000000 --checkpoint results/ckpt_tier1_a.json
	for k in 5 6 7 8 9 10; do \
		./engine_b --k $$k --n-start 0 --n-end 100000000 --threads 8 --checkpoint results/ckpt_tier1_b_k$$k.json; \
	done

sweep-tier2: all
	@mkdir -p results
	./engine_a --k-min 5 --k-max 40 --n-max 50000000 --checkpoint results/ckpt_tier2_a.json
	for k in 5 6 7 8; do \
		./engine_b --k $$k --n-start 0 --n-end 1000000000 --threads 8 --checkpoint results/ckpt_tier2_b_k$$k.json; \
	done

clean:
	rm -rf engine_a engine_b engine_c build
