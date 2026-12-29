import Lake
open Lake DSL

package stendhal where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib Stendhal where
  roots := #[`Stendhal]
