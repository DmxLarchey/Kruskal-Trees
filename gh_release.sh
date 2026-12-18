#!/bin/bash

git push || exit 1

tag="${1:?Error: You must provide a version tag as the first argument.}"

if gh release view "$tag" >/dev/null 2>&1; then
  echo "Error: Release '$tag' already exists on GitHub." >&2
  exit 1
fi

if git rev-parse "$tag" >/dev/null 2>&1; then
  echo "Error: Local Git tag '$tag' already exists." >&2
  exit 1
fi

repo=$(gh repo view --json name -q .name)

version="v$tag"
rname="$repo $version"
aname="$repo-$tag.tar.gz"

git tag -a "$tag" -m "Release $version"
git push origin "$tag"

tmp=$(mktemp /tmp/gh-release-notes.XXXXXXXXX.md)

# Optional: pre-fill the file with a template or commit messages
echo "<!-- What is noticeable about the $rname release -->" > "$tmp"

# Open the user's preferred editor (falls back to nano or vi)
"${EDITOR:-nano}" "$tmp"

perl -i -0pe 's/<!--.*?-->//gs' "$tmp"

echo "Release name: $rname"
echo "Tag: $tag"
echo "Archive name: $aname"
echo "Release notes:"
cat "$tmp"

gh release create "$tag" --title "$rname"  --notes-file "$tmp"
rm -f "$aname"
gh release download "$tag" --archive=tar.gz -O "$aname"
sha=`sha256sum "$aname"`
echo "sha256sum: $sha"
gh release upload "$tag" "$aname"

rm  -f "$aname" "$tmp"


