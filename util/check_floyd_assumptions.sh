#!/usr/bin/env bash
# Usage: check_floyd_assumptions.sh probe coqtop [load-path arguments ...]
exec python3 "$(dirname "$0")/check_floyd_assumptions.py" "$@"
