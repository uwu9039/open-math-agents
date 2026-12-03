import AuslanderBuchsbaum
import gemini_dim_check
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

open IsLocalRing Module Ideal TensorProduct

namespace SerreHandoff

/-- Verification of the Mathlib bridge from module support dimension to quotient Krull dimension
for cyclic prime quotients `S ⧸ P`. -/
theorem supportDim_quotient_eq_ringKrullDim_verified
    (S : Type) [CommRing S] (P : Ideal S) :
    Module.supportDim S (S ⧸ P) = ringKrullDim (S ⧸ P) :=
  Module.supportDim_quotient_eq_ringKrullDim P

/-- Specializing the general `SerreMultiplicityConjectures.supportDim_add_supportDim_le_ringKrullDim`
inequality to two prime quotients `S ⧸ P` and `S ⧸ Q` yields the exact statement of
`OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H1`. -/
theorem h3_r1_h1_of_supportDim_ineq
    (hdim_ineq : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
      (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
      [AddCommGroup N] [Module R N] [Module.Finite R N],
      IsFiniteLength R (M ⊗[R] N) →
      Module.supportDim R M + Module.supportDim R N ≤ ringKrullDim R) :
    ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
      (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ≤ ringKrullDim S := by
  intro S _ _ _ P Q _ _ hfin
  let _ : Module.Finite S (S ⧸ P) :=
    Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
  let _ : Module.Finite S (S ⧸ Q) :=
    Module.Finite.of_surjective (Submodule.mkQ Q) (Submodule.mkQ_surjective Q)
  have hineq := hdim_ineq S (S ⧸ P) (S ⧸ Q) hfin
  rwa [Module.supportDim_quotient_eq_ringKrullDim P,
    Module.supportDim_quotient_eq_ringKrullDim Q] at hineq

/-- Any proper non-maximal prime `P ≠ maximalIdeal S` in a local ring gives `1 ≤ dim (S ⧸ P)`. -/
theorem one_le_ringKrullDim_quotient_of_ne_maximalIdeal
    (S : Type) [CommRing S] [IsLocalRing S]
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ maximalIdeal S) :
    (1 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
  let _ : Nontrivial (S ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr ‹P.IsPrime›.ne_top
  let _ : IsLocalRing (S ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have hm_map : (maximalIdeal S).map (Ideal.Quotient.mk P) = maximalIdeal (S ⧸ P) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have hP_lt : P < maximalIdeal S :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal ‹P.IsPrime›.ne_top) hP_ne
  obtain ⟨x, hx_m, hx_nP⟩ := (SetLike.lt_iff_le_and_exists.mp hP_lt).2
  have hmax_ne_bot : (⊥ : Ideal (S ⧸ P)) < maximalIdeal (S ⧸ P) := by
    rw [bot_lt_iff_ne_bot]
    intro h0
    have hx_q : Ideal.Quotient.mk P x ∈ maximalIdeal (S ⧸ P) := by
      rw [← hm_map]
      exact Ideal.mem_map_of_mem _ hx_m
    rw [h0, Ideal.mem_bot] at hx_q
    exact hx_nP (Ideal.Quotient.eq_zero_iff_mem.mp hx_q)
  let p₀ : PrimeSpectrum (S ⧸ P) := ⟨⊥, inferInstance⟩
  let p₁ : PrimeSpectrum (S ⧸ P) := ⟨maximalIdeal (S ⧸ P), inferInstance⟩
  have hlt : p₀ < p₁ := hmax_ne_bot
  let l : LTSeries (PrimeSpectrum (S ⧸ P)) :=
    { length := 1
      toFun := fun i => if i = 0 then p₀ else p₁
      step := fun ⟨i, hi⟩ => by
        have hi0 : i = 0 := by omega
        subst hi0
        exact hlt }
  have _ : Nonempty (PrimeSpectrum (S ⧸ P)) := ⟨p₀⟩
  change (1 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (S ⧸ P))
  rw [Order.krullDim_eq_iSup_length]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun s : LTSeries (PrimeSpectrum (S ⧸ P)) => (s.length : ℕ∞)) l)

/-- Structural dichotomy for `R1.H3.R1.H2` (vanishing) using `SerreHandoff.regularLocal_ufd`:
any pair of nonprincipal, non-maximal primes `P, Q` in a regular local ring `S` forces `dim S ≥ 3`,
and in the boundary dimension `dim S = 3` forces `ht(P) = ht(Q) = 2` and `dim(S/P) = dim(S/Q) = 1`. -/
theorem vanishing_nonprincipal_dim_dichotomy
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hP : ¬ P.IsPrincipal) (hQ : ¬ Q.IsPrincipal)
    (hP_ne : P ≠ maximalIdeal S) (hQ_ne : Q ≠ maximalIdeal S) :
    (3 ≤ (maximalIdeal S).spanFinrank ∧ (3 : WithBot ℕ∞) ≤ ringKrullDim S) ∧
    ((maximalIdeal S).spanFinrank = 3 →
      P.height = 2 ∧ Q.height = 2 ∧
      ringKrullDim (S ⧸ P) = 1 ∧ ringKrullDim (S ⧸ Q) = 1) := by
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  let _ : UniqueFactorizationMonoid S := regularLocal_ufd S
  obtain ⟨p, hp_eq⟩ := exists_nat_ringKrullDim_quotient P
  obtain ⟨q, hq_eq⟩ := exists_nat_ringKrullDim_quotient Q
  let d : ℕ := (maximalIdeal S).spanFinrank
  have hd_eq : ringKrullDim S = (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hp2 : ringKrullDim (S ⧸ P) + 2 ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_two_le P hP
  have hq2 : ringKrullDim (S ⧸ Q) + 2 ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_two_le Q hQ
  have hp1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) :=
    one_le_ringKrullDim_quotient_of_ne_maximalIdeal S P hP_ne
  have hq1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) :=
    one_le_ringKrullDim_quotient_of_ne_maximalIdeal S Q hQ_ne
  rw [hp_eq, hd_eq] at hp2
  rw [hq_eq, hd_eq] at hq2
  rw [hp_eq] at hp1
  rw [hq_eq] at hq1
  have hp2_nat : p + 2 ≤ d := by exact_mod_cast hp2
  have hq2_nat : q + 2 ≤ d := by exact_mod_cast hq2
  have hp1_nat : 1 ≤ p := by exact_mod_cast hp1
  have hq1_nat : 1 ≤ q := by exact_mod_cast hq1
  have hd3 : 3 ≤ d := by omega
  have hd3_kd : (3 : WithBot ℕ∞) ≤ ringKrullDim S := by
    rw [hd_eq]
    exact_mod_cast hd3
  refine ⟨⟨hd3, hd3_kd⟩, fun hd_eq3 => ?_⟩
  have hp_val : p = 1 := by omega
  have hq_val : q = 1 := by omega
  have hP_ge2 : (2 : ℕ∞) ≤ P.height := two_le_height_of_not_isPrincipal P hP
  have hQ_ge2 : (2 : ℕ∞) ≤ Q.height := two_le_height_of_not_isPrincipal Q hQ
  have hP_add : ringKrullDim (S ⧸ P) + (P.height : WithBot ℕ∞) ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_height_le P
  have hQ_add : ringKrullDim (S ⧸ Q) + (Q.height : WithBot ℕ∞) ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_height_le Q
  have hd_val : d = 3 := hd_eq3
  rw [hp_eq, hp_val, hd_eq, hd_val] at hP_add
  rw [hq_eq, hq_val, hd_eq, hd_val] at hQ_add
  have hP_le2 : P.height ≤ 2 := by
    have h1 : (1 : ℕ∞) + P.height ≤ 3 := WithBot.coe_le_coe.mp (by simpa using hP_add)
    cases hh : P.height with
    | top =>
      rw [hh] at h1
      simp at h1
    | coe k =>
      rw [hh] at h1
      norm_cast at h1 ⊢
      omega
  have hQ_le2 : Q.height ≤ 2 := by
    have h1 : (1 : ℕ∞) + Q.height ≤ 3 := WithBot.coe_le_coe.mp (by simpa using hQ_add)
    cases hh : Q.height with
    | top =>
      rw [hh] at h1
      simp at h1
    | coe k =>
      rw [hh] at h1
      norm_cast at h1 ⊢
      omega
  refine ⟨le_antisymm hP_le2 hP_ge2, le_antisymm hQ_le2 hQ_ge2, ?_, ?_⟩
  · rw [hp_eq, hp_val]; rfl
  · rw [hq_eq, hq_val]; rfl

#print axioms supportDim_quotient_eq_ringKrullDim_verified
#print axioms h3_r1_h1_of_supportDim_ineq
#print axioms vanishing_nonprincipal_dim_dichotomy

end SerreHandoff
