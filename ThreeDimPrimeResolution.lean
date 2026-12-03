import AuslanderBuchsbaum

open IsLocalRing Module Ideal TensorProduct

namespace SerreHandoff

/-- Elementary 2-subgroup avoidance in a Noetherian local ring of positive dimension:
if `P` is a prime ideal with `P ≠ maximalIdeal S`, then there exists `x ∈ m \ (m² ∪ P)`. -/
theorem exists_regular_param_notMem_prime
    (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {d : ℕ} (hdim : (maximalIdeal S).spanFinrank = d + 1)
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ maximalIdeal S) :
    ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S ^ 2 ∧ x ∉ P := by
  have hm_not_sq : ¬ (maximalIdeal S ≤ maximalIdeal S ^ 2) := maximalIdeal_not_le_sq hdim
  have hm_not_P : ¬ (maximalIdeal S ≤ P) := fun hle =>
    hP_ne (le_antisymm (IsLocalRing.le_maximalIdeal ‹P.IsPrime›.ne_top) hle)
  obtain ⟨a, ha_m, ha_sq⟩ := SetLike.not_le_iff_exists.mp hm_not_sq
  obtain ⟨b, hb_m, hb_P⟩ := SetLike.not_le_iff_exists.mp hm_not_P
  by_cases ha_P : a ∈ P
  · by_cases hb_sq : b ∈ maximalIdeal S ^ 2
    · refine ⟨a + b, (maximalIdeal S).add_mem ha_m hb_m, ?_, ?_⟩
      · intro hab
        have h : a = (a + b) - b := by ring
        rw [h] at ha_sq
        exact ha_sq ((maximalIdeal S ^ 2).sub_mem hab hb_sq)
      · intro hab
        have h : b = (a + b) - a := by ring
        rw [h] at hb_P
        exact hb_P (P.sub_mem hab ha_P)
    · exact ⟨b, hb_m, hb_sq, hb_P⟩
  · exact ⟨a, ha_m, ha_sq, ha_P⟩

/-- If `ringKrullDim (S ⧸ P) = 1`, then `P ≠ maximalIdeal S`. -/
theorem ne_maximalIdeal_of_ringKrullDim_quot_eq_one
    (S : Type) [CommRing S] [IsLocalRing S]
    (P : Ideal S) (hP1 : ringKrullDim (S ⧸ P) = 1) :
    P ≠ maximalIdeal S := by
  intro hEq
  subst hEq
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
  have h0 : ringKrullDim (S ⧸ maximalIdeal S) = 0 :=
    ringKrullDim_eq_zero_of_isField (Field.toIsField (S ⧸ maximalIdeal S))
  rw [h0] at hP1
  exact zero_ne_one hP1

/-- Dimension-drop finite free resolution for `S ⧸ P` when `P ≠ maximalIdeal S`:
selecting `x ∈ m \ (m² ∪ P)` makes `S ⧸ (x)` a regular local ring of dimension `d`,
on which `S ⧸ (x) ⊗[S] (S ⧸ P)` has a finite free resolution of length `d`;
`finiteFreeRes_of_baseChange_quot` lifts it back to `FiniteFreeRes S d (S ⧸ P)`. -/
theorem finiteFreeRes_quot_of_ne_maximalIdeal
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    {d : ℕ} (hdim : (maximalIdeal S).spanFinrank = d + 1)
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ maximalIdeal S) :
    FiniteFreeRes S d (S ⧸ P) := by
  obtain ⟨x, hx_m, hx_sq, hx_P⟩ := exists_regular_param_notMem_prime S hdim P hP_ne
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  have hx_ne : x ≠ 0 := fun h0 => hx_sq (h0 ▸ Ideal.zero_mem _)
  have hx_nzd : x ∈ nonZeroDivisors S := mem_nonZeroDivisors_iff_ne_zero.mpr hx_ne
  have hreg_mod : ∀ z : S ⧸ P, x • z = 0 → z = 0 := fun z hz => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hmem : x * s ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Algebra.smul_def] using hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((‹P.IsPrime›.mem_or_mem hmem).resolve_left hx_P)
  let I := Ideal.span ({x} : Set S)
  have hI_le : I ≤ maximalIdeal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_m)
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ hI_le))
  let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let _ : IsLocalRing (S ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨hreg_q, hdim_q⟩ := isRegularLocalRing_quotient_span_singleton hdim hx_m hx_sq
  let _ : IsRegularLocalRing (S ⧸ I) := hreg_q
  have _ : Module.Finite S (S ⧸ P) :=
    Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
  have _ : Module.Finite (S ⧸ I) ((S ⧸ I) ⊗[S] (S ⧸ P)) := inferInstance
  have hres_q : FiniteFreeRes (S ⧸ I) d ((S ⧸ I) ⊗[S] (S ⧸ P)) := by
    rw [← hdim_q]
    exact @finiteFreeRes_of_isRegularLocalRing (S ⧸ I) _ hreg_q ((S ⧸ I) ⊗[S] (S ⧸ P)) _ _ _
  exact finiteFreeRes_of_baseChange_quot hx_m hx_nzd d (S ⧸ P) hreg_mod hres_q

/-- Three-dimensional specialization: if `dim S = 3` and `dim(S ⧸ P) = 1`, then `S ⧸ P` admits
a finite free resolution of length 2. -/
theorem finiteFreeRes_two_quot_of_dim_three_quot_dim_one
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (hdim : (maximalIdeal S).spanFinrank = 3)
    (P : Ideal S) [P.IsPrime] (hP1 : ringKrullDim (S ⧸ P) = 1) :
    FiniteFreeRes S 2 (S ⧸ P) :=
  finiteFreeRes_quot_of_ne_maximalIdeal S hdim P
    (ne_maximalIdeal_of_ringKrullDim_quot_eq_one S P hP1)

/-- General Schanuel descent to the ideal `P`: in a regular local ring `S` of dimension `k + 2`,
any non-maximal prime `P` admits a finite free resolution of length `k` (via the natural
surjection `S →ₗ[S] (S ⧸ P)` and `finiteFreeRes_ker_of_succ`). -/
theorem finiteFreeRes_ideal_of_ne_maximalIdeal
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    {k : ℕ} (hdim : (maximalIdeal S).spanFinrank = k + 2)
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ maximalIdeal S) :
    FiniteFreeRes S k P := by
  have hquot : FiniteFreeRes S (k + 1) (S ⧸ P) :=
    finiteFreeRes_quot_of_ne_maximalIdeal S hdim P hP_ne
  have hker : FiniteFreeRes S k (LinearMap.ker (Submodule.mkQ P)) :=
    finiteFreeRes_ker_of_succ k (S ⧸ P) S (Submodule.mkQ P) (Submodule.mkQ_surjective P) hquot
  exact finiteFreeRes_of_equiv
    (LinearEquiv.ofEq (LinearMap.ker (Submodule.mkQ P)) P (Submodule.ker_mkQ P)) hker

/-- Three-dimensional acceptance target: in a 3-dimensional regular local ring `S`, any prime `P`
with `ringKrullDim (S ⧸ P) = 1` admits a length-1 finite free resolution `FiniteFreeRes S 1 P`. -/
theorem finiteFreeRes_one_of_dim_three_quot_dim_one
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (hdim : (maximalIdeal S).spanFinrank = 3)
    (P : Ideal S) [P.IsPrime] (hP1 : ringKrullDim (S ⧸ P) = 1) :
    FiniteFreeRes S 1 P :=
  finiteFreeRes_ideal_of_ne_maximalIdeal S hdim P
    (ne_maximalIdeal_of_ringKrullDim_quot_eq_one S P hP1)

#print axioms exists_regular_param_notMem_prime
#print axioms ne_maximalIdeal_of_ringKrullDim_quot_eq_one
#print axioms finiteFreeRes_quot_of_ne_maximalIdeal
#print axioms finiteFreeRes_two_quot_of_dim_three_quot_dim_one
#print axioms finiteFreeRes_ideal_of_ne_maximalIdeal
#print axioms finiteFreeRes_one_of_dim_three_quot_dim_one

end SerreHandoff
