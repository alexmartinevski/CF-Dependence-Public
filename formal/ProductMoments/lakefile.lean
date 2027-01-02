import Lake
open Lake DSL

package cf_product_moments where
  version := v!"0.1.0"
  fixedToolchain := true

require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "f0b4c8150aa0dbc758aff1291410c5ae335aff3a"

@[default_target]
lean_lib CF where
