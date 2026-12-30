#!/bin/sh
set -eu
test "$#" -eq 1
environment_dir=$(CDPATH='' cd -- "$1" && pwd)
package_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
topic_dir=$(CDPATH='' cd -- "$package_dir/../../.." && pwd)
target_file="$topic_dir/lean/targets/proposition/Target.lean"
verify_digest() {
  actual=$(LC_ALL=C shasum -a 256 "$2")
  test "${actual%% *}" = "$1"
}
verify_digest 1bb9bfa56d042f2064d7a53a80f643e9cb1c9104bc1447a26153c267179922ed "$environment_dir/lake-manifest.json"
verify_digest 955328a13ab3502ad02eae34a5944807286d2cf003a6ae4b4930823759a7f39b "$environment_dir/lakefile.toml"
verify_digest ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c "$environment_dir/lean-toolchain"
verify_digest 9b3ac9ff6a085e7e95f5e5eb084617d1320bbf33322684eb0811f02a3422698e "$target_file"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/tarsi-separator.XXXXXXXX")
trap 'rm -rf -- "$build_dir"' EXIT
lean_check() {
  elan run leanprover/lean4:v4.35.0 lake -d "$environment_dir" env \
    lean --trust=0 -j1 -DwarningAsError=true "$@"
}
cd "$topic_dir"
lean_check -o "$build_dir/Target.olean" "$target_file"
lean_check -o "$build_dir/TarsiSeparator.olean" "$package_dir/TarsiSeparator.lean"
LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}" lean_check "$package_dir/TarsiTargetBridge.lean"
lean_check -o "$build_dir/TarsiOreBoundary.olean" "$package_dir/TarsiOreBoundary.lean"
LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}" lean_check "$package_dir/TarsiOreBoundaryCertificate.lean"
