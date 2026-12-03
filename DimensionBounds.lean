import Mathlib.Data.Nat.Basic

/-- Numerical part of the complementary-dimension branch, once the two
nonprincipal prime quotients have codimension at least two. -/
theorem complementary_dim_ge_four (d p q : ℕ)
    (hp : p + 2 ≤ d) (hq : q + 2 ≤ d) (hsum : p + q = d) : 4 ≤ d := by
  omega
