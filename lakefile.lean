import Lake
open Lake DSL

package cf_formal where
  version := v!"0.1.0"
  fixedToolchain := true

require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "f0b4c8150aa0dbc758aff1291410c5ae335aff3a"

lean_lib CF where
  roots := #[`CF.P33.BaseCost, `CF.P33.Denominator, `CF.P33.Envelope, `CF.P33.Field, `CF.P33.Independence, `CF.P33.Inertia, `CF.P33.InertiaQ, `CF.P33.Irreducible, `CF.P33.Local, `CF.P33.Main, `CF.P33.Model, `CF.P33.Modulus, `CF.P33.PairPoly, `CF.P33.Perm, `CF.P33.Residue, `CF.P33.Response, `CF.P33.Side, `CF.P33.Source, `CF.P33.Symmetric, `CF.P33.Tail, `CF.P33.Variance, `CF.P33.Weights]

lean_lib P33Contract where

lean_lib Challenge where

@[default_target]
lean_lib Solution where
