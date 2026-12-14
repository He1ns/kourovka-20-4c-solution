import Lake
open Lake DSL

package kourovka204c where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0-rc2"

@[default_target]
lean_lib Kourovka204c where
  roots := #[`Kourovka204c]
