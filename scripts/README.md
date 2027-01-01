# Scripts for working on cslib

This directory contains miscellaneous scripts that are useful for working on or with cslib.
When adding a new script, please make sure to document it here, so other readers have a chance
to learn about it as well!

## Current scripts and their purpose

**Documentation generation**
- `gendocs.sh`
  Generates the documentation for cslib using `lake`.

**Devcontainer helpers**
- `setup-mistral-vibe.sh`
  Installs the Mistral Vibe VS Code extension (`mistralai.mistral-vibe-code`) if
  missing and ensures required Mistral config entries for the `lean` agent and the `lean-lsp` MCP server are present.

  **Usage:**
  ```bash
  ./scripts/setup-mistral-vibe.sh
  ```

  **Optional environment variable:**
  - `MISTRAL_CONFIG_FILE`: Override the path to `config.toml`.

**Applying suggestions**
- `runSkimmer.sh` applies all the "Try this" suggestions that building `Cslib` and `CslibTests`
  currently produces, using [Skimmer](https://github.com/thorimur/skimmer). In particular, this
  applies the replacements suggested by deprecation warnings, such as the ones that appear after
  bumping Mathlib. The [workflow that bumps Mathlib](/.github/workflows/lake-update.yml) runs it
  on the pull requests it opens for Mathlib commits that cslib is incompatible with.

  **Usage:**
  ```bash
  ./scripts/runSkimmer.sh
  ```

  `runSkimmer.sh --on tgt1 tgt2 ...` applies only to those lake targets (libraries, modules) within
  cslib, see `runSkimmer.sh -h` for the other options. Suggestions are only applied to a library if
  all of it builds, so fix any errors first.

  The script is adapted from the one in Mathlib. It builds cslib from the side package
  `SideSkimmer`, which avoids the need for including `skimmer` as a dependency of cslib.
  The side package has its own copy of the dependencies of cslib, under `SideSkimmer/.lake`.

  NOTE: the functionality exposed by this script is very experimental, and subject to change.
  Please report issues to Thomas Murrills on Zulip.

**Init Imports**
- `CheckInitImports.lean` (run by `lake exe checkInitImports`) checks that all files publicly import
  `Cslib.Init`, directly or transitively.
