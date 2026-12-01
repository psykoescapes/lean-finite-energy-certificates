#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 1 ] || [ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]; then
  echo "Usage on x86_64 Linux: bash scripts/install-lean-linux.sh NEW_DIRECTORY" >&2
  exit 2
fi

destination=$1
version=4.33.1
checksum=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
source_url="https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst"
archive="$destination/lean.tar.zst"

if [ -e "$destination" ]; then
  shopt -s nullglob dotglob
  entries=("$destination"/*)
  if [ "${#entries[@]}" -ne 1 ] || [ "${entries[0]}" != "$archive" ] || [ ! -f "$archive" ]; then
    echo "Choose a new directory or one containing only a partial or verified Lean archive." >&2
    exit 2
  fi
else
  mkdir -- "$destination"
fi

verify() {
  printf '%s  %s\n' "$checksum" "$archive" | sha256sum --check "$@"
}
if ! verify --status; then
  curl --fail --silent --show-error --location --retry 2 --max-time 1500 \
    --continue-at - --output "$archive" "$source_url"
fi
verify
tar --zstd -xf "$archive" -C "$destination" --strip-components=1
rm -- "$archive"
"$destination/bin/lean" --version
