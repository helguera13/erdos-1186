# Source from the Lake project root.
export MATHLIB_CACHE_DIR="$PWD/.build/cache"
if [ -x "$PWD/.build/toolchain/bin/lean" ]; then
  export PATH="$PWD/.build/toolchain/bin:$PATH"
fi
