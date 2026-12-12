import Lake
open Lake DSL

package «erdos650-123-1005»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

lean_lib AP8
lean_lib AP8Bridge
lean_lib Base
lean_lib Full650
lean_lib Exact650
lean_lib Snug
lean_lib Upper1005

@[default_target]
lean_lib Audit
