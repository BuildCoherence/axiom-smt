#!/usr/bin/env bash
set -euo pipefail
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
tree=$1
shift
exec python3 "$script_dir/../gate.py" "$tree" --precheck-only "$@"
