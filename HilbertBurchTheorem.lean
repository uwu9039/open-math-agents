import HilbertBurchMatrix
import HilbertBurchLift

open IsLocalRing Module Ideal BigOperators TensorProduct

namespace SerreHandoff

/-!
## Part 2A: Nonzero proportionality in the fraction field `FractionRing S`

Given `mp : MatrixPresentation S P` over an integral domain `S`, whenever `mp.gen i₀ ≠ 0`,
we prove `signedMaximalMinor mp.matrix i₀ ≠ 0` and deduce that `signedMaximalMinor mp.matrix`
is a nonzero scalar multiple of `mp.gen` over `FractionRing S`.
(Integrality and unitness of that scalar factor are treated separately in Part 2B.)
-/

/-- If `mp.gen i₀ ≠ 0`, then deleting row `i₀` from `mp.matrix` leaves a square matrix with
nonzero determinant over `S`. -/
theorem signedMaximalMinor_ne_zero_of_gen_ne_zero
    (S : Type) [CommRing S] [IsDomain S]
    {P : Ideal S} (mp : MatrixPresentation S P)
    (i₀ : Fin (mp.r + 1)) (hi₀ : mp.gen i₀ ≠ 0) :
    signedMaximalMinor mp.matrix i₀ ≠ 0 := by
  let Kf := FractionRing S
  let ι : S →+* Kf := algebraMap S Kf
  have hι_inj : Function.Injective ι := IsFractionRing.injective S Kf
  have hι0 : ι (mp.gen i₀) ≠ 0 := fun h => hi₀ (hι_inj (h.trans (map_zero ι).symm))
  let M : Matrix (Fin (mp.r + 1)) (Fin mp.r) S := mp.matrix
  let MK : Matrix (Fin (mp.r + 1)) (Fin mp.r) Kf := M.map ι
  let B : Matrix (Fin mp.r) (Fin mp.r) Kf := MK.submatrix i₀.succAbove id
  have hMK_inj : Function.Injective MK.mulVec := by
    intro v₁ v₂ hv
    apply sub_eq_zero.mp
    let v := v₁ - v₂
    have hv0 : MK.mulVec v = 0 := by
      change MK.mulVec (v₁ - v₂) = 0
      rw [Matrix.mulVec_sub, hv, sub_self]
    obtain ⟨⟨c, hc_mem⟩, hcv⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) v
    choose vS hvS using hcv
    have hvS' : ∀ j : Fin mp.r, ι c * v j = ι (vS j) := fun j => by
      have h := hvS j
      simpa [Submonoid.smul_def, Algebra.smul_def] using h.symm
    have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
    have hιc_ne : ι c ≠ 0 := fun h => hc_ne (hι_inj (h.trans (map_zero ι).symm))
    have hMul0 : M.mulVec vS = 0 := by
      ext i
      apply hι_inj
      rw [Pi.zero_apply, map_zero]
      have h1 : ι (M.mulVec vS i) = ι c * MK.mulVec v i := by
        change ι (∑ j : Fin mp.r, M i j * vS j) = ι c * ∑ j : Fin mp.r, ι (M i j) * v j
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, ← hvS' j]
        ring
      rw [h1, hv0, Pi.zero_apply, mul_zero]
    have hvS0 : vS = 0 := mp.inj (hMul0.trans (Matrix.mulVec_zero M).symm)
    ext j
    have hmul := (hvS' j).symm
    rw [hvS0, Pi.zero_apply, map_zero, eq_comm, mul_eq_zero] at hmul
    exact hmul.resolve_left hιc_ne
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let w : Fin (mp.r + 1) → Kf := MK.mulVec v
    have hw_erase : ∀ i ∈ Finset.univ.erase i₀, w i = 0 := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
      have hBm : B.mulVec v m = w (i₀.succAbove m) := by
        change (∑ j : Fin mp.r, ι (M (i₀.succAbove m) j) * v j) =
          ∑ j : Fin mp.r, ι (M (i₀.succAbove m) j) * v j
        rfl
      rw [← hm, ← hBm]
      exact congrFun hv m
    have hdot_w : (∑ i : Fin (mp.r + 1), ι (mp.gen i) * w i) = 0 := by
      have hcol : ∀ j : Fin mp.r, (∑ i : Fin (mp.r + 1), ι (mp.gen i) * ι (M i j)) = 0 := by
        intro j
        have hmv : M.mulVec (Pi.single j (1 : S)) = fun i => M i j := by
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hS : (∑ i : Fin (mp.r + 1), mp.gen i * M i j) = 0 := by
          convert (mp.ker_eq _).mpr ⟨Pi.single j 1, hmv⟩
        rw [← map_zero ι, ← hS, map_sum]
        refine Finset.sum_congr rfl fun i _ => (map_mul ι (mp.gen i) (M i j)).symm
      calc
        (∑ i : Fin (mp.r + 1), ι (mp.gen i) * w i)
            = ∑ i : Fin (mp.r + 1), ι (mp.gen i) * ∑ j : Fin mp.r, ι (M i j) * v j := rfl
        _ = ∑ j : Fin mp.r, (∑ i : Fin (mp.r + 1), ι (mp.gen i) * ι (M i j)) * v j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        _ = 0 := by simp [hcol]
    have hsum_split : (∑ i : Fin (mp.r + 1), ι (mp.gen i) * w i) = ι (mp.gen i₀) * w i₀ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : ∑ i ∈ Finset.univ.erase i₀, ι (mp.gen i) * w i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hw_erase i hi, mul_zero]
      rw [h0, add_zero]
    have hwi0 : w i₀ = 0 := by
      rw [hsum_split] at hdot_w
      exact (mul_eq_zero.mp hdot_w).resolve_left hι0
    have hw0 : MK.mulVec v = 0 := by
      ext i
      by_cases h : i = i₀
      · subst h
        exact hwi0
      · exact hw_erase i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
    exact hMK_inj (hw0.trans (Matrix.mulVec_zero MK).symm)
  have hB_surj : Function.Surjective B.mulVecLin :=
    LinearMap.surjective_of_injective hB_inj
  choose cols hcols using fun j : Fin mp.r => hB_surj (Pi.single j (1 : Kf))
  let N : Matrix (Fin mp.r) (Fin mp.r) Kf := Matrix.of fun l j => cols j l
  have hBN : B * N = 1 := by
    ext m j
    have hm : B.mulVec (cols j) m = (Pi.single j (1 : Kf) : Fin mp.r → Kf) m :=
      congrFun (hcols j) m
    have hmul : (B * N) m j = B.mulVec (cols j) m := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
    rw [hmul, hm]
    simp [Matrix.one_apply, Pi.single_apply]
  have hB_det_ne : B.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hBN
  have hdet_ne : (M.submatrix i₀.succAbove id).det ≠ 0 := by
    intro h0
    apply hB_det_ne
    have hmap : B = (M.submatrix i₀.succAbove id).map ι := by
      ext a b
      rfl
    rw [hmap]
    change (ι.mapMatrix (M.submatrix i₀.succAbove id)).det = 0
    rw [← RingHom.map_det ι, h0, map_zero]
  unfold signedMaximalMinor
  have hsign_ne : (-1 : S) ^ (i₀ : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero hsign_ne hdet_ne

/-- Nonzero proportionality in `FractionRing S`: if `P ≠ ⊥`, there is a nonzero scalar
`c : FractionRing S` such that `ι (signedMaximalMinor mp.matrix i) = c * ι (mp.gen i)` for all `i`. -/
theorem signedMaximalMinor_proportional_in_fractionRing
    (S : Type) [CommRing S] [IsDomain S]
    {P : Ideal S} (hP_ne : P ≠ ⊥) (mp : MatrixPresentation S P) :
    ∃ c : FractionRing S, c ≠ 0 ∧
      ∀ i : Fin (mp.r + 1),
        algebraMap S (FractionRing S) (signedMaximalMinor mp.matrix i) =
          c * algebraMap S (FractionRing S) (mp.gen i) := by
  have ha_ne0 : ∃ i₀ : Fin (mp.r + 1), mp.gen i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : P = ⊥ := by
      rw [← mp.span_eq, Ideal.span_eq_bot]
      rintro x ⟨i, rfl⟩
      exact hall i
    exact hP_ne hbot
  obtain ⟨i₀, hi₀⟩ := ha_ne0
  have hΔ0 : signedMaximalMinor mp.matrix i₀ ≠ 0 :=
    signedMaximalMinor_ne_zero_of_gen_ne_zero S mp i₀ hi₀
  let Kf := FractionRing S
  let ι : S →+* Kf := algebraMap S Kf
  have hι_inj : Function.Injective ι := IsFractionRing.injective S Kf
  have hι_a0 : ι (mp.gen i₀) ≠ 0 := fun h => hi₀ (hι_inj (h.trans (map_zero ι).symm))
  have hι_Δ0 : ι (signedMaximalMinor mp.matrix i₀) ≠ 0 :=
    fun h => hΔ0 (hι_inj (h.trans (map_zero ι).symm))
  let c : Kf := ι (signedMaximalMinor mp.matrix i₀) / ι (mp.gen i₀)
  refine ⟨c, div_ne_zero hι_Δ0 hι_a0, fun i => ?_⟩
  let w : Fin (mp.r + 1) → S := fun k =>
    mp.gen i₀ * (Pi.single i (1 : S) : Fin (mp.r + 1) → S) k -
      mp.gen i * (Pi.single i₀ (1 : S) : Fin (mp.r + 1) → S) k
  have hw0 : (∑ k : Fin (mp.r + 1), mp.gen k * w k) = 0 := by
    simp only [w, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  obtain ⟨v, hv⟩ := (mp.ker_eq w).mp hw0
  have hdot : (∑ k : Fin (mp.r + 1), signedMaximalMinor mp.matrix k * w k) = 0 := by
    have hv' := signedMaximalMinor_dot_mulVec mp.matrix v
    simpa [hv] using hv'
  have hrelS : signedMaximalMinor mp.matrix i * mp.gen i₀ =
      signedMaximalMinor mp.matrix i₀ * mp.gen i := by
    have hcalc : (∑ k : Fin (mp.r + 1), signedMaximalMinor mp.matrix k * w k) =
        signedMaximalMinor mp.matrix i * mp.gen i₀ -
          signedMaximalMinor mp.matrix i₀ * mp.gen i := by
      simp only [w, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcalc] at hdot
    exact sub_eq_zero.mp hdot
  have hrelK : ι (signedMaximalMinor mp.matrix i) * ι (mp.gen i₀) =
      ι (signedMaximalMinor mp.matrix i₀) * ι (mp.gen i) := by
    rw [← map_mul, ← map_mul, hrelS]
  apply mul_right_cancel₀ hι_a0
  calc
    ι (signedMaximalMinor mp.matrix i) * ι (mp.gen i₀)
        = ι (signedMaximalMinor mp.matrix i₀) * ι (mp.gen i) := hrelK
    _ = (ι (signedMaximalMinor mp.matrix i₀) / ι (mp.gen i₀)) * ι (mp.gen i₀) * ι (mp.gen i) := by
        rw [div_mul_cancel₀ _ hι_a0]
    _ = c * ι (mp.gen i) * ι (mp.gen i₀) := by
        dsimp [c]
        ring

/-!
## Part 2B: Integrality and unitness of the proportionality factor in `S`

Here we establish that when `S` is a regular local ring (hence a UFD by `regularLocal_ufd`)
and `P` has height `≥ 2`, the nonzero proportionality factor in `FractionRing S` actually lies
in `Sˣ`.
-/

/-- Key matrix power identity: for any `i₁`, there exists a square matrix `N` over `S` such that
`(mp.matrix.submatrix i₁.succAbove id).det * N.det = mp.gen i₁ ^ mp.r`. -/
theorem det_submatrix_mul_eq_pow
    (S : Type) [CommRing S] {P : Ideal S} (mp : MatrixPresentation S P)
    (i₁ : Fin (mp.r + 1)) :
    ∃ N : Matrix (Fin mp.r) (Fin mp.r) S,
      (mp.matrix.submatrix i₁.succAbove id).det * N.det = mp.gen i₁ ^ mp.r := by
  let w : Fin mp.r → Fin (mp.r + 1) → S := fun k j =>
    mp.gen i₁ * (Pi.single (i₁.succAbove k) (1 : S) : Fin (mp.r + 1) → S) j -
      mp.gen (i₁.succAbove k) * (Pi.single i₁ (1 : S) : Fin (mp.r + 1) → S) j
  have hw0 : ∀ k : Fin mp.r, (∑ j : Fin (mp.r + 1), mp.gen j * w k j) = 0 := by
    intro k
    simp only [w, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  choose v hv using fun k => (mp.ker_eq (w k)).mp (hw0 k)
  let N : Matrix (Fin mp.r) (Fin mp.r) S := Matrix.of fun l k => v k l
  refine ⟨N, ?_⟩
  have hmul : (mp.matrix.submatrix i₁.succAbove id) * N =
      mp.gen i₁ • (1 : Matrix (Fin mp.r) (Fin mp.r) S) := by
    ext m k
    have hmv : mp.matrix.mulVec (v k) (i₁.succAbove m) = w k (i₁.succAbove m) :=
      congrFun (hv k) (i₁.succAbove m)
    have hmul_entry : ((mp.matrix.submatrix i₁.succAbove id) * N) m k =
        mp.matrix.mulVec (v k) (i₁.succAbove m) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
    rw [hmul_entry, hmv]
    have hne : i₁.succAbove m ≠ i₁ := Fin.succAbove_ne i₁ m
    have heq_iff : i₁.succAbove k = i₁.succAbove m ↔ k = m :=
      i₁.succAbove_right_injective.eq_iff
    by_cases hmk : m = k
    · subst hmk
      simp [w, hne, Pi.single_apply]
    · have hkm : k ≠ m := Ne.symm hmk
      have hne2 : i₁.succAbove m ≠ i₁.succAbove k := fun h => hkm (heq_iff.mp h.symm)
      simp [w, hne, hne2, hmk, Pi.single_apply]
  calc
    (mp.matrix.submatrix i₁.succAbove id).det * N.det
        = ((mp.matrix.submatrix i₁.succAbove id) * N).det := (Matrix.det_mul _ _).symm
    _ = (mp.gen i₁ • (1 : Matrix (Fin mp.r) (Fin mp.r) S)).det := by rw [hmul]
    _ = mp.gen i₁ ^ mp.r := by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- A principal prime ideal in a Noetherian ring has height at most 1. -/
theorem prime_height_le_one_of_prime (S : Type) [CommRing S] [IsNoetherianRing S]
    (q : S) (hq : Prime q) :
    (Ideal.span ({q} : Set S)).height ≤ 1 := by
  let Q : Ideal S := Ideal.span ({q} : Set S)
  have hQ_prime : Q.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hQ_min : Q ∈ (Ideal.span (({q} : Finset S) : Set S)).minimalPrimes := by
    refine ⟨⟨hQ_prime, by simp [Q]⟩, fun J hJ _ => ?_⟩
    simpa [Q] using hJ.2
  simpa [Q] using Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ_min

/-- Unit proportionality in `S`: over a regular local ring `S`, if `P ≠ ⊥` has height `≥ 2`,
then `signedMaximalMinor mp.matrix` equals `d • mp.gen` for a unit `d : Sˣ`. -/
theorem signedMaximalMinor_eq_unit_mul_gen
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    {P : Ideal S} [P.IsPrime] (hP_ne : P ≠ ⊥) (hP_ht : 2 ≤ P.height)
    (mp : MatrixPresentation S P) :
    ∃ d : Sˣ, ∀ i : Fin (mp.r + 1), signedMaximalMinor mp.matrix i = (d : S) * mp.gen i := by
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  let _ : UniqueFactorizationMonoid S := regularLocal_ufd S
  have ha_ne0 : ∃ i₀ : Fin (mp.r + 1), mp.gen i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : P = ⊥ := by
      rw [← mp.span_eq, Ideal.span_eq_bot]
      rintro x ⟨i, rfl⟩
      exact hall i
    exact hP_ne hbot
  obtain ⟨i₀, hi₀⟩ := ha_ne0
  have hΔ0 : signedMaximalMinor mp.matrix i₀ ≠ 0 :=
    signedMaximalMinor_ne_zero_of_gen_ne_zero S mp i₀ hi₀
  obtain ⟨c, _, hc_prop⟩ := signedMaximalMinor_proportional_in_fractionRing S hP_ne mp
  have hcross : ∀ i : Fin (mp.r + 1),
      mp.gen i₀ * signedMaximalMinor mp.matrix i = signedMaximalMinor mp.matrix i₀ * mp.gen i := by
    intro i
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul, map_mul, hc_prop i, hc_prop i₀]
    ring
  have hnot_le_span : ∀ (q : S), Prime q → ¬ (P ≤ Ideal.span ({q} : Set S)) := by
    intro q hq hle
    have hQ_prime : (Ideal.span ({q} : Set S)).IsPrime :=
      (Ideal.span_singleton_prime hq.ne_zero).mpr hq
    have h1 : P.height ≤ (Ideal.span ({q} : Set S)).height := Ideal.height_mono hle
    have h2 : (Ideal.span ({q} : Set S)).height ≤ 1 := prime_height_le_one_of_prime S q hq
    have hle1 : P.height ≤ 1 := h1.trans h2
    exact absurd (hP_ht.trans hle1) (by decide)
  -- Integrality: find `d0 : S` with `Δ = d0 * a` by `WfDvdMonoid.wellFounded_dvdNotUnit`.
  have hdiv_claim : ∀ (y : S), y ≠ 0 → ∀ (x : S),
      (∀ i : Fin (mp.r + 1), y * signedMaximalMinor mp.matrix i = x * mp.gen i) →
      ∃ d0 : S, ∀ i : Fin (mp.r + 1), signedMaximalMinor mp.matrix i = d0 * mp.gen i := by
    intro y
    induction y using (wellFounded_dvdNotUnit (α := S)).induction with
    | h y ih =>
      intro hy0 x hxy
      by_cases hyu : IsUnit y
      · obtain ⟨u, rfl⟩ := hyu
        refine ⟨((u⁻¹ : Sˣ) : S) * x, fun i => ?_⟩
        have hi := congrArg (fun t : S => ((u⁻¹ : Sˣ) : S) * t) (hxy i)
        simpa [← mul_assoc] using hi
      · obtain ⟨q, hq_irr, hqy⟩ := WfDvdMonoid.exists_irreducible_factor hyu hy0
        have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        obtain ⟨y', hy'⟩ := hqy
        have hy'0 : y' ≠ 0 := right_ne_zero_of_mul (hy' ▸ hy0)
        have hdvd_not : DvdNotUnit y' y :=
          ⟨hy'0, q, hq_prime.not_isUnit, by rw [hy', mul_comm]⟩
        have hqx : q ∣ x := by
          by_contra hnqx
          have hP_le : P ≤ Ideal.span ({q} : Set S) := by
            rw [← mp.span_eq, Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            have hdvd_mul : q ∣ x * mp.gen i := by
              rw [← hxy i, hy', mul_assoc]
              exact dvd_mul_right q _
            exact Ideal.mem_span_singleton.mpr ((hq_prime.dvd_or_dvd hdvd_mul).resolve_left hnqx)
          exact hnot_le_span q hq_prime hP_le
        obtain ⟨x', hx'⟩ := hqx
        refine ih y' hdvd_not hy'0 x' fun i => ?_
        apply mul_left_cancel₀ hq_prime.ne_zero
        calc
          q * (y' * signedMaximalMinor mp.matrix i)
              = y * signedMaximalMinor mp.matrix i := by rw [hy', mul_assoc]
          _ = x * mp.gen i := hxy i
          _ = q * (x' * mp.gen i) := by rw [hx', mul_assoc]
  obtain ⟨d0, hd0⟩ := hdiv_claim (mp.gen i₀) hi₀ (signedMaximalMinor mp.matrix i₀) hcross
  have hd0_ne0 : d0 ≠ 0 := by
    intro h0
    apply hΔ0
    rw [hd0 i₀, h0, zero_mul]
  -- UFD unitness check: no prime `q` can divide `d0`.
  have hd0_unit : IsUnit d0 := by
    by_contra hnunit
    obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnunit hd0_ne0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hex_i1 : ∃ i₁ : Fin (mp.r + 1), ¬ q ∣ mp.gen i₁ := by
      by_contra hall
      push Not at hall
      have hP_le : P ≤ Ideal.span ({q} : Set S) := by
        rw [← mp.span_eq, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_span_singleton.mpr (hall i)
      exact hnot_le_span q hq_prime hP_le
    obtain ⟨i₁, hi₁⟩ := hex_i1
    obtain ⟨N, hN⟩ := det_submatrix_mul_eq_pow S mp i₁
    have hq_pow : q ∣ mp.gen i₁ ^ mp.r := by
      rw [← hN]
      have hq_minor : q ∣ signedMaximalMinor mp.matrix i₁ :=
        dvd_trans hqd (by rw [hd0 i₁]; exact dvd_mul_right d0 _)
      have hq_det : q ∣ (mp.matrix.submatrix i₁.succAbove id).det := by
        unfold signedMaximalMinor at hq_minor
        have hsign_unit : IsUnit ((-1 : S) ^ (i₁ : ℕ)) := isUnit_neg_one.pow _
        exact (hq_prime.dvd_or_dvd hq_minor).resolve_left (fun h => hq_prime.not_isUnit (isUnit_of_dvd_unit h hsign_unit))
      exact dvd_mul_of_dvd_left hq_det N.det
    exact hi₁ (hq_prime.dvd_of_dvd_pow hq_pow)
  obtain ⟨d, rfl⟩ := hd0_unit
  exact ⟨d, hd0⟩

/-!
## Part 2C: Full `HilbertBurchPresentation` and 3-dimensional vanishing
-/

/-- Assemble a `HilbertBurchPresentation S P` from `FiniteFreeRes S 1 P` when `P` is a prime of
height `≥ 2` over a regular local ring `S`. -/
theorem exists_hilbertBurchPresentation_of_finiteFreeRes_one
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ ⊥) (hP_ht : 2 ≤ P.height)
    (hres : FiniteFreeRes S 1 P) :
    Nonempty (HilbertBurchPresentation S P) := by
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  obtain ⟨mp⟩ := exists_matrixPresentation_of_finiteFreeRes_one S P hP_ne hres
  obtain ⟨d, hd⟩ := signedMaximalMinor_eq_unit_mul_gen S hP_ne hP_ht mp
  have hideal : maximalMinorIdeal mp.matrix = P := by
    apply le_antisymm
    · unfold maximalMinorIdeal
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hd i]
      have hmem0 : mp.gen i ∈ Ideal.span (Set.range mp.gen) := Ideal.subset_span ⟨i, rfl⟩
      have hmem : mp.gen i ∈ P := mp.span_eq.le hmem0
      exact Ideal.mul_mem_left _ (d : S) hmem
    · calc
        P = Ideal.span (Set.range mp.gen) := mp.span_eq.symm
        _ ≤ maximalMinorIdeal mp.matrix := by
            rw [Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            have hgi : mp.gen i = ((d⁻¹ : Sˣ) : S) * signedMaximalMinor mp.matrix i := by
              rw [hd i, ← mul_assoc, Units.inv_mul, one_mul]
            rw [hgi]
            exact Ideal.mul_mem_left _ ((d⁻¹ : Sˣ) : S)
              (Ideal.subset_span ⟨i, rfl⟩ : signedMaximalMinor mp.matrix i ∈ maximalMinorIdeal mp.matrix)
  have hexact : ∀ w : Fin (mp.r + 1) → S,
      (∑ i : Fin (mp.r + 1), signedMaximalMinor mp.matrix i * w i) = 0 →
      ∃ v : Fin mp.r → S, mp.matrix.mulVec v = w := by
    intro w hw
    apply (mp.ker_eq w).mp
    have hmul : (d : S) * (∑ i : Fin (mp.r + 1), mp.gen i * w i) = 0 := by
      calc
        (d : S) * (∑ i : Fin (mp.r + 1), mp.gen i * w i)
            = ∑ i : Fin (mp.r + 1), ((d : S) * mp.gen i) * w i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin (mp.r + 1), signedMaximalMinor mp.matrix i * w i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hd i]
        _ = 0 := hw
    exact (mul_eq_zero.mp hmul).resolve_left d.ne_zero
  exact ⟨⟨mp.r, mp.matrix, hideal, hexact⟩⟩

/-- Every height-2 prime ideal in a 3-dimensional regular local ring `S` satisfies
`ringKrullDim (S ⧸ P) = 1`. -/
theorem ringKrullDim_quot_eq_one_of_dim_three_height_two
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (hdim : (maximalIdeal S).spanFinrank = 3)
    (P : Ideal S) [P.IsPrime] (hP_ht : P.height = 2) :
    ringKrullDim (S ⧸ P) = 1 := by
  have hS3 : ringKrullDim S = 3 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hdim]
    rfl
  have hm_ht : (maximalIdeal S).height = 3 := by
    have h1 : ((maximalIdeal S).height : WithBot ℕ∞) = (3 : WithBot ℕ∞) := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hS3]
    exact WithBot.coe_inj.mp h1
  have hP_ne_max : P ≠ maximalIdeal S := by
    intro hEq
    rw [hEq, hm_ht] at hP_ht
    exact absurd hP_ht (by decide)
  obtain ⟨dp, hdp⟩ :=
    OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1.ringKrullDim_quotient_eq_natCast
      P ‹P.IsPrime›.ne_top
  have hadd : ringKrullDim (S ⧸ P) + (P.height : WithBot ℕ∞) ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_height_le P
  rw [hdp, hP_ht, hS3] at hadd
  have hdp_le : dp ≤ 1 := by
    have hnat : dp + 2 ≤ 3 := by
      have h' : ((dp + 2 : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := by
        simpa using hadd
      exact Nat.cast_le.mp h'
    omega
  have hdp_ne0 : dp ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hdp
    let _ : IsLocalRing (S ⧸ P) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have hbot_lt : (⊥ : Ideal (S ⧸ P)) < maximalIdeal (S ⧸ P) := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      have hcomap : (maximalIdeal (S ⧸ P)).comap (Ideal.Quotient.mk P) =
          (⊥ : Ideal (S ⧸ P)).comap (Ideal.Quotient.mk P) := congrArg _ heq.symm
      have hmS : (maximalIdeal (S ⧸ P)).comap (Ideal.Quotient.mk P) = maximalIdeal S :=
        IsLocalRing.eq_maximalIdeal
          (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
      have hbS : (⊥ : Ideal (S ⧸ P)).comap (Ideal.Quotient.mk P) = P := by
        ext x
        simp [Ideal.Quotient.eq_zero_iff_mem]
      rw [hmS, hbS] at hcomap
      exact hP_ne_max hcomap.symm
    have hm_ht_pos : (0 : ℕ∞) < (maximalIdeal (S ⧸ P)).height := by
      have hm_fh : (maximalIdeal (S ⧸ P)).FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
      have _ : (⊥ : Ideal (S ⧸ P)).IsPrime := Ideal.isPrime_bot
      have hstrict := Ideal.height_strict_mono_of_isPrime_of_isPrime hbot_lt
      simpa using hstrict
    have hm_le_kd : ((maximalIdeal (S ⧸ P)).height : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    rw [hdp] at hm_le_kd
    have hm_le0 : (maximalIdeal (S ⧸ P)).height ≤ 0 := WithBot.coe_le_coe.mp hm_le_kd
    exact absurd (lt_of_lt_of_le hm_ht_pos hm_le0) (lt_irrefl 0)
  have hdp_eq1 : dp = 1 := by omega
  rw [hdp, hdp_eq1]
  rfl

/-- Three-dimensional `HilbertBurchPresentation` from `dim S = 3` and `P.height = 2`. -/
theorem exists_hilbertBurchPresentation_of_dim_three_height_two
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (hdim : (maximalIdeal S).spanFinrank = 3)
    (P : Ideal S) [P.IsPrime] (hP_ht : P.height = 2) :
    Nonempty (HilbertBurchPresentation S P) := by
  have hP_ne : P ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.height_bot] at hP_ht
    exact absurd hP_ht (by decide)
  have hP1 : ringKrullDim (S ⧸ P) = 1 :=
    ringKrullDim_quot_eq_one_of_dim_three_height_two S hdim P hP_ht
  have hP_ge2 : (2 : ℕ∞) ≤ P.height := by rw [hP_ht]
  exact exists_hilbertBurchPresentation_of_finiteFreeRes_one S P hP_ne hP_ge2
    (finiteFreeRes_one_of_dim_three_quot_dim_one S hdim P hP1)

/-- Vanishing on a 3-dimensional regular hypersurface quotient `S = A ⧸ (f)` of a complete
non-ramified regular local ring `A`, whenever `P.height = 2 ∨ Q.height = 2`. -/
theorem vanishing_of_dim_three_height_two_unramified_quotient
    (A : Type) [CommRing A] [IsRegularLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hnonram : (ringChar (ResidueField A) : A) = 0 ∨
      (ringChar (ResidueField A) : A) ∉ maximalIdeal A ^ 2)
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (hregS : IsRegularLocalRing (A ⧸ Ideal.span {f}))
    (hdimS : (maximalIdeal (A ⧸ Ideal.span {f})).spanFinrank = 3)
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (hht : P.height = 2 ∨ Q.height = 2)
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q)))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    Module.intersectionMultiplicity (A ⧸ Ideal.span {f})
      ((A ⧸ Ideal.span {f}) ⧸ P) ((A ⧸ Ideal.span {f}) ⧸ Q) = 0 := by
  let _ : IsRegularLocalRing (A ⧸ Ideal.span {f}) := hregS
  have hHB : Nonempty (HilbertBurchPresentation (A ⧸ Ideal.span {f}) P) ∨
      Nonempty (HilbertBurchPresentation (A ⧸ Ideal.span {f}) Q) := by
    rcases hht with hP | hQ
    · exact Or.inl (exists_hilbertBurchPresentation_of_dim_three_height_two _ hdimS P hP)
    · exact Or.inr (exists_hilbertBurchPresentation_of_dim_three_height_two _ hdimS Q hQ)
  exact vanishing_of_hilbertBurch_unramified_quotient A hnonram f hf_max hf_ne hregS P Q
    hHB hfin hlt

/-- Full 3-dimensional vanishing on any regular hypersurface quotient `S = A ⧸ (f)` of a
complete non-ramified regular local ring `A`. -/
theorem vanishing_of_dim_three_unramified_quotient
    (A : Type) [CommRing A] [IsRegularLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hnonram : (ringChar (ResidueField A) : A) = 0 ∨
      (ringChar (ResidueField A) : A) ∉ maximalIdeal A ^ 2)
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (hregS : IsRegularLocalRing (A ⧸ Ideal.span {f}))
    (hdimS : (maximalIdeal (A ⧸ Ideal.span {f})).spanFinrank = 3)
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q)))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    Module.intersectionMultiplicity (A ⧸ Ideal.span {f})
      ((A ⧸ Ideal.span {f}) ⧸ P) ((A ⧸ Ideal.span {f}) ⧸ Q) = 0 := by
  let S := A ⧸ Ideal.span {f}
  let _ : IsRegularLocalRing S := hregS
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  let _ : UniqueFactorizationMonoid S := regularLocal_ufd S
  by_cases hprinc : P.IsPrincipal ∨ Q.IsPrincipal
  · exact vanishing_of_isPrincipal_unramified_quotient A hnonram f hf_max hf_ne hregS P Q
      hprinc hfin hlt
  · push Not at hprinc
    rcases hprinc with ⟨hPn, hQn⟩
    have hS3 : ringKrullDim S = 3 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hdimS]
      rfl
    have hm_ht : (maximalIdeal S).height = 3 := by
      have h1 : ((maximalIdeal S).height : WithBot ℕ∞) = (3 : WithBot ℕ∞) := by
        rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hS3]
      exact WithBot.coe_inj.mp h1
    by_cases hPmax : P = maximalIdeal S
    · by_cases hQmax : Q = maximalIdeal S
      · obtain ⟨x, hx_m, hx2⟩ := SetLike.not_le_iff_exists.mp (maximalIdeal_not_le_sq hdimS)
        have hx0 : x ≠ 0 := fun h0 => hx2 (h0 ▸ Ideal.zero_mem _)
        have hreg_q := (isRegularLocalRing_quotient_span_singleton hdimS hx_m hx2).1
        have hPQ : (P ⊔ Q).radical = maximalIdeal S := by
          rw [hPmax, hQmax, sup_idem, (maximalIdeal.isMaximal S).isPrime.radical]
        exact SerreH4Proof.serre_h4_main S x hx_m hx0 hreg_q P Q
          (hPmax ▸ hx_m) (hQmax ▸ hx_m) hPQ
      · have hQ_ge2 : (2 : ℕ∞) ≤ Q.height := two_le_height_of_not_isPrincipal Q hQn
        have hQ_lt : Q < maximalIdeal S := lt_of_le_of_ne (le_maximalIdeal ‹Q.IsPrime›.ne_top) hQmax
        have hm_fh : (maximalIdeal S).FiniteHeight := by
          rw [Ideal.finiteHeight_iff]
          right
          exact hm_ht ▸ WithTop.coe_ne_top
        have hQ_lt3 : Q.height < 3 := by
          rw [← hm_ht]
          exact Ideal.height_strict_mono_of_isPrime_of_isPrime hQ_lt
        have hQ2 : Q.height = 2 := by
          cases hh : Q.height with
          | top => rw [hh] at hQ_lt3; exact absurd hQ_lt3 (not_lt_of_ge le_top)
          | coe k =>
            rw [hh] at hQ_ge2 hQ_lt3
            norm_cast at hQ_ge2 hQ_lt3 ⊢
            omega
        exact vanishing_of_dim_three_height_two_unramified_quotient A hnonram f hf_max hf_ne
          hregS hdimS P Q (Or.inr hQ2) hfin hlt
    · have hP_ge2 : (2 : ℕ∞) ≤ P.height := two_le_height_of_not_isPrincipal P hPn
      have hP_lt : P < maximalIdeal S := lt_of_le_of_ne (le_maximalIdeal ‹P.IsPrime›.ne_top) hPmax
      have hm_fh : (maximalIdeal S).FiniteHeight := by
        rw [Ideal.finiteHeight_iff]
        right
        exact hm_ht ▸ WithTop.coe_ne_top
      have hP_lt3 : P.height < 3 := by
        rw [← hm_ht]
        exact Ideal.height_strict_mono_of_isPrime_of_isPrime hP_lt
      have hP2 : P.height = 2 := by
        cases hh : P.height with
        | top => rw [hh] at hP_lt3; exact absurd hP_lt3 (not_lt_of_ge le_top)
        | coe k =>
          rw [hh] at hP_ge2 hP_lt3
          norm_cast at hP_ge2 hP_lt3 ⊢
          omega
      exact vanishing_of_dim_three_height_two_unramified_quotient A hnonram f hf_max hf_ne
        hregS hdimS P Q (Or.inl hP2) hfin hlt

#print axioms signedMaximalMinor_ne_zero_of_gen_ne_zero
#print axioms signedMaximalMinor_proportional_in_fractionRing
#print axioms det_submatrix_mul_eq_pow
#print axioms prime_height_le_one_of_prime
#print axioms signedMaximalMinor_eq_unit_mul_gen
#print axioms exists_hilbertBurchPresentation_of_finiteFreeRes_one
#print axioms ringKrullDim_quot_eq_one_of_dim_three_height_two
#print axioms exists_hilbertBurchPresentation_of_dim_three_height_two
#print axioms vanishing_of_dim_three_height_two_unramified_quotient
#print axioms vanishing_of_dim_three_unramified_quotient

end SerreHandoff
