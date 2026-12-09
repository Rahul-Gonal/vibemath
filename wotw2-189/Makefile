CXX := clang++
CXXFLAGS := -std=c++23 -O3 -march=native -Wall -Wextra -Werror -pthread
ASANFLAGS := -std=c++23 -O2 -g -Wall -Wextra -Werror -pthread -fsanitize=address,undefined -fno-omit-frame-pointer
PYTHON := .venv/bin/python
WORKERS ?= 8
TIMEOUT ?= 300

.PHONY: all asan test clean repro-n14 slack-ladder cut-sweep

all: build/liboracle189.dylib build/engine_dense_sample

asan: build/liboracle189_asan.dylib build/engine_dense_sample_asan build/test_oracle_asan build/bruteforce_check

build:
	mkdir -p build

build/bruteforce_check: tests/bruteforce_check.cpp | build
	$(CXX) $(CXXFLAGS) tests/bruteforce_check.cpp -o $@

build/liboracle189.dylib: src/oracle_core.cpp src/oracle_core.hpp | build
	$(CXX) $(CXXFLAGS) -fPIC -dynamiclib src/oracle_core.cpp -o $@

build/liboracle189_asan.dylib: src/oracle_core.cpp src/oracle_core.hpp | build
	$(CXX) $(ASANFLAGS) -fPIC -dynamiclib src/oracle_core.cpp -o $@

build/engine_dense_sample: src/oracle_core.cpp src/oracle_core.hpp src/engine_dense_sample.cpp | build
	$(CXX) $(CXXFLAGS) src/oracle_core.cpp src/engine_dense_sample.cpp -o $@

build/engine_dense_sample_asan: src/oracle_core.cpp src/oracle_core.hpp src/engine_dense_sample.cpp | build
	$(CXX) $(ASANFLAGS) src/oracle_core.cpp src/engine_dense_sample.cpp -o $@

build/test_oracle_asan: tests/test_oracle_asan.cpp | build build/liboracle189_asan.dylib
	$(CXX) $(ASANFLAGS) tests/test_oracle_asan.cpp -o $@

test: all asan
	python3 verifier/verify_189.py --self-test
	./build/test_oracle_asan
	./build/engine_dense_sample_asan --self-test
	$(PYTHON) tests/test_suite.py

repro-n14: all
	$(PYTHON) src/cegar_sat.py --n-min 11 --n-max 13 --slack 0 --workers $(WORKERS) --timeout $(TIMEOUT) --out results/repro_n11_13.json
	$(PYTHON) src/cegar_sat.py --n 14 --slack 0 --workers $(WORKERS) --timeout $(TIMEOUT) --out results/repro_n14.json

slack-ladder: all
	$(PYTHON) src/cegar_sat.py --n-min 10 --n-max 15 --slack-ladder --workers $(WORKERS) --timeout $(TIMEOUT) --out results/slack_ladder_summary.json

cut-sweep: all
	$(PYTHON) src/cegar_sat.py --n-min 12 --n-max 15 --slack 0 --cut-sweep --workers $(WORKERS) --timeout $(TIMEOUT) --out results/cut_sweep_s0.json
	$(PYTHON) src/cegar_sat.py --n-min 12 --n-max 15 --slack 1 --cut-sweep --workers $(WORKERS) --timeout $(TIMEOUT) --out results/cut_sweep_s1.json

clean:
	rm -rf build
