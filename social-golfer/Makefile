CXX := clang++
CXXFLAGS := -std=c++23 -O3 -march=native -Wall -Wextra -Werror -pthread
ASANFLAGS := -std=c++23 -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror -pthread
PYTHON ?= python3

BUILD_DIR := build
RESULTS_DIR := results

.PHONY: all asan test hunt-r9 clean

all: $(BUILD_DIR)/sgp_search

$(BUILD_DIR)/sgp_search: src/sgp_search.cpp
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $< -o $@

asan: $(BUILD_DIR)/sgp_search_asan

$(BUILD_DIR)/sgp_search_asan: src/sgp_search.cpp
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(ASANFLAGS) $< -o $@

test: all asan
	$(PYTHON) verifier/verify_sgp.py --self-test
	$(PYTHON) tests/test_suite.py

hunt-r9: all
	@mkdir -p $(RESULTS_DIR)
	./$(BUILD_DIR)/sgp_search --rounds 9 --threads 8 --time 120 --out $(RESULTS_DIR)/best_r9.json --export-prefixes $(RESULTS_DIR)/prefixes_r9.jsonl
	$(PYTHON) src/sgp_sat_finisher.py --prefixes $(RESULTS_DIR)/prefixes_r9.jsonl --workers 8 --timeout-per-prefix 30 --out $(RESULTS_DIR)/sat_r9_hit.json

clean:
	rm -rf $(BUILD_DIR)
