#!/bin/bash

tag="${1:?Error: You must provide a version tag as the first argument.}"

gh release delete "$tag" --cleanup-tag --yes



