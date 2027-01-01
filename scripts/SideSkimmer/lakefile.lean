/-
Copyright (c) 2027 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

import Lake

open Lake DSL

package "side-skimmer"

require "skimmer" from git "https://github.com/thorimur/skimmer" @ "v0.0.1+try-this"
require cslib from ".." / ".."
