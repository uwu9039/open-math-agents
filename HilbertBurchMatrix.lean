import ThreeDimPrimeResolution
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

open IsLocalRing Module Ideal BigOperators

namespace SerreHandoff

/-- Explicit `(r + 1) × r` matrix presentation of a nonzero ideal `P` over an integral domain `S`,
encoding `0 → S^r —matrix→ S^(r+1) —gen→ P → 0`. -/
structure MatrixPresentation (S : Type) [CommRing S] (P : Ideal S) where
  r : ℕ
  matrix : Matrix (Fin (r + 1)) (Fin r) S
  gen : Fin (r + 1) → S
  inj : Function.Injective matrix.mulVec
  span_eq : Ideal.span (Set.range gen) = P
  ker_eq : ∀ w : Fin (r + 1) → S,
    (∑ i : Fin (r + 1), gen i * w i) = 0 ↔
    ∃ v : Fin r → S, matrix.mulVec v = w

private lemma exists_nat_matrixPresentation_of_finiteFreeRes_one
    (S : Type) [CommRing S] [IsDomain S]
    (P : Ideal S) (hP_ne : P ≠ ⊥) (hres : FiniteFreeRes S 1 P) :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) S) (a : Fin m → S),
      Function.Injective M.mulVec ∧
      Ideal.span (Set.range a) = P ∧
      (∀ w : Fin m → S, (∑ i : Fin m, a i * w i) = 0 ↔ ∃ v : Fin n → S, M.mulVec v = w) ∧
      m = n + 1 := by
  obtain ⟨F₀, _, _, hfinF₀, hfreeF₀, φ, hφ_surj, hfinK, hfreeK⟩ := hres
  let _ : Module.Finite S F₀ := hfinF₀
  let _ : Module.Free S F₀ := hfreeF₀
  let _ : Module.Finite S (LinearMap.ker φ) := hfinK
  let _ : Module.Free S (LinearMap.ker φ) := hfreeK
  let ι₀ := Module.Free.ChooseBasisIndex S F₀
  let ι₁ := Module.Free.ChooseBasisIndex S (LinearMap.ker φ)
  let m : ℕ := Fintype.card ι₀
  let n : ℕ := Fintype.card ι₁
  let e₀ : F₀ ≃ₗ[S] (Fin m → S) :=
    ((Module.Free.chooseBasis S F₀).reindex (Fintype.equivFin ι₀)).equivFun
  let e₁ : LinearMap.ker φ ≃ₗ[S] (Fin n → S) :=
    ((Module.Free.chooseBasis S (LinearMap.ker φ)).reindex (Fintype.equivFin ι₁)).equivFun
  let a : Fin m → S := fun i => (φ (e₀.symm (Pi.single i 1))).1
  let M : Matrix (Fin m) (Fin n) S :=
    Matrix.of fun i j => e₀ (e₁.symm (Pi.single j 1)).1 i
  have hM_mul : ∀ (v : Fin n → S), M.mulVec v = e₀ (e₁.symm v).1 := by
    intro v
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : S) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hmul_sum : M.mulVec v = ∑ j : Fin n, v j • M.mulVec (Pi.single j 1) := by
      conv_lhs => rw [hv_sum]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
    have hcol : ∀ j : Fin n, M.mulVec (Pi.single j 1) = e₀ (e₁.symm (Pi.single j 1)).1 := by
      intro j
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, M]
    calc
      M.mulVec v = ∑ j : Fin n, v j • e₀ (e₁.symm (Pi.single j 1)).1 := by
        rw [hmul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hcol j]
      _ = e₀ (∑ j : Fin n, v j • (e₁.symm (Pi.single j 1)).1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => (map_smul e₀ _ _).symm
      _ = e₀ (e₁.symm (∑ j : Fin n, v j • Pi.single j (1 : S))).1 := by
        congr 1
        simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      _ = e₀ (e₁.symm v).1 := by rw [← hv_sum]
  have hM_inj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    have heq : e₀ (e₁.symm v₁).1 = e₀ (e₁.symm v₂).1 := by
      rw [← hM_mul v₁, ← hM_mul v₂, hv]
    exact e₁.symm.injective (Subtype.ext (e₀.injective heq))
  have hdot_eq : ∀ w : Fin m → S, (∑ i : Fin m, a i * w i) = (φ (e₀.symm w)).1 := by
    intro w
    have hw_sum : w = ∑ i : Fin m, w i • Pi.single i (1 : S) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hφ_sum : φ (e₀.symm w) = ∑ i : Fin m, w i • φ (e₀.symm (Pi.single i 1)) := by
      conv_lhs => rw [hw_sum]
      simp only [map_sum, map_smul]
    calc
      (∑ i : Fin m, a i * w i) = ∑ i : Fin m, w i * (φ (e₀.symm (Pi.single i 1))).1 := by
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = (∑ i : Fin m, w i • φ (e₀.symm (Pi.single i 1))).1 := by
        simp [smul_eq_mul]
      _ = (φ (e₀.symm w)).1 := by rw [← hφ_sum]
  have hspan_eq : Ideal.span (Set.range a) = P := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (φ (e₀.symm (Pi.single i 1))).2
    · intro p hp
      obtain ⟨u, hu⟩ := hφ_surj ⟨p, hp⟩
      have hp_eq : ∑ i : Fin m, a i * e₀ u i = p := by
        rw [hdot_eq (e₀ u), e₀.symm_apply_apply, hu]
      rw [← hp_eq]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right (e₀ u i) _ (Ideal.subset_span ⟨i, rfl⟩)
  have hker_eq : ∀ w : Fin m → S,
      (∑ i : Fin m, a i * w i) = 0 ↔ ∃ v : Fin n → S, M.mulVec v = w := by
    intro w
    constructor
    · intro hw
      have hmem : e₀.symm w ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        simpa [hdot_eq w] using hw
      refine ⟨e₁ ⟨e₀.symm w, hmem⟩, ?_⟩
      rw [hM_mul]
      simp
    · rintro ⟨v, rfl⟩
      rw [hdot_eq, hM_mul, e₀.symm_apply_apply, LinearMap.mem_ker.mp (e₁.symm v).2]
      rfl
  -- Dimension count in `Kf := FractionRing S`: `m = n + 1`.
  let Kf := FractionRing S
  let ι : S →+* Kf := algebraMap S Kf
  have hι_inj : Function.Injective ι := IsFractionRing.injective S Kf
  let fK : (Fin n → Kf) →ₗ[Kf] (Fin m → Kf) := Matrix.mulVecLin (M.map ι)
  let gK : (Fin m → Kf) →ₗ[Kf] Kf :=
    { toFun := fun w => ∑ i : Fin m, ι (a i) * w i
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hfK_inj : Function.Injective fK := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨⟨c, hc_mem⟩, hcv⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) v
    choose vS hvS using hcv
    have hvS' : ∀ j : Fin n, ι c * v j = ι (vS j) := fun j => by
      have h := hvS j
      simpa [Submonoid.smul_def, Algebra.smul_def] using h.symm
    have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
    have hιc_ne : ι c ≠ 0 := fun h => hc_ne (hι_inj (h.trans (map_zero ι).symm))
    have hMul0 : M.mulVec vS = 0 := by
      ext i
      apply hι_inj
      rw [Pi.zero_apply, map_zero]
      have h1 : ι (M.mulVec vS i) = (c • fK v) i := by
        rw [Pi.smul_apply, Algebra.smul_def]
        change ι (∑ j : Fin n, M i j * vS j) = ι c * ∑ j : Fin n, ι (M i j) * v j
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, ← hvS' j]
        ring
      rw [h1, hv, smul_zero, Pi.zero_apply]
    have hvS0 : vS = 0 := hM_inj (hMul0.trans (Matrix.mulVec_zero M).symm)
    ext j
    have hmul := (hvS' j).symm
    rw [hvS0, Pi.zero_apply, map_zero, eq_comm, mul_eq_zero] at hmul
    exact hmul.resolve_left hιc_ne
  have hgK_surj : Function.Surjective gK := by
    have ha_ne0 : ∃ i₀ : Fin m, a i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : P = ⊥ := by
        rw [← hspan_eq, Ideal.span_eq_bot]
        rintro x ⟨i, rfl⟩
        exact hall i
      exact hP_ne hbot
    obtain ⟨i₀, hi₀⟩ := ha_ne0
    have hι0 : ι (a i₀) ≠ 0 := fun h => hi₀ (hι_inj (h.trans (map_zero ι).symm))
    intro y
    refine ⟨Pi.single i₀ (y / ι (a i₀)), ?_⟩
    simp [gK, Pi.single_apply, mul_div_cancel₀ _ hι0]
  have hker_range : LinearMap.ker gK = LinearMap.range fK := by
    ext w
    constructor
    · intro hw
      rw [LinearMap.mem_ker] at hw
      obtain ⟨⟨c, hc_mem⟩, hcw⟩ :=
        IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) w
      choose wS hwS using hcw
      have hwS' : ∀ i : Fin m, ι c * w i = ι (wS i) := fun i => by
        have h := hwS i
        simpa [Submonoid.smul_def, Algebra.smul_def] using h.symm
      have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
      have hιc_ne : ι c ≠ 0 := fun h => hc_ne (hι_inj (h.trans (map_zero ι).symm))
      have hsumS : (∑ i : Fin m, a i * wS i) = 0 := by
        apply hι_inj
        rw [map_zero, map_sum]
        calc
          (∑ i : Fin m, ι (a i * wS i))
              = ∑ i : Fin m, ι c * (ι (a i) * w i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_mul, ← hwS' i]
                ring
          _ = ι c * gK w := by rw [← Finset.mul_sum]; rfl
          _ = 0 := by rw [hw, mul_zero]
      obtain ⟨vS, hvS⟩ := (hker_eq wS).mp hsumS
      refine ⟨fun j => ι (vS j) / ι c, ?_⟩
      ext i
      apply mul_left_cancel₀ hιc_ne
      calc
        ι c * fK (fun j => ι (vS j) / ι c) i
            = ι c * ∑ j : Fin n, ι (M i j) * (ι (vS j) / ι c) := rfl
        _ = ∑ j : Fin n, ι (M i j * vS j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, mul_comm (ι c), mul_assoc, div_mul_cancel₀ _ hιc_ne]
        _ = ι (M.mulVec vS i) := (map_sum ι _ _).symm
        _ = ι (wS i) := by rw [hvS]
        _ = ι c * w i := (hwS' i).symm
    · rintro ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ i : Fin m, ι (a i) * ∑ j : Fin n, ι (M i j) * v j) = 0
      have hcol : ∀ j : Fin n, (∑ i : Fin m, ι (a i) * ι (M i j)) = 0 := by
        intro j
        have hmv : M.mulVec (Pi.single j (1 : S)) = fun i => M i j := by
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hS : (∑ i : Fin m, a i * M i j) = 0 := by
          convert (hker_eq _).mpr ⟨Pi.single j 1, hmv⟩
        rw [← map_zero ι, ← hS, map_sum]
        refine Finset.sum_congr rfl fun i _ => (map_mul ι (a i) (M i j)).symm
      calc
        (∑ i : Fin m, ι (a i) * ∑ j : Fin n, ι (M i j) * v j)
            = ∑ j : Fin n, (∑ i : Fin m, ι (a i) * ι (M i j)) * v j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        _ = 0 := by simp [hcol]
  have hrank := LinearMap.finrank_range_add_finrank_ker gK
  have hfin_range_g : Module.finrank Kf (LinearMap.range gK) = 1 := by
    rw [LinearMap.range_eq_top.mpr hgK_surj, finrank_top, Module.finrank_self]
  have hfin_ker_g : Module.finrank Kf (LinearMap.ker gK) = n := by
    rw [hker_range, LinearMap.finrank_range_of_inj hfK_inj, Module.finrank_fin_fun]
  have hm_eq : m = n + 1 := by
    rw [hfin_range_g, hfin_ker_g, Module.finrank_fin_fun] at hrank
    linarith
  exact ⟨m, n, M, a, hM_inj, hspan_eq, hker_eq, hm_eq⟩

/-- Convert a length-1 finite free resolution of a nonzero ideal `P` over an integral domain `S`
into an `(r + 1) × r` matrix presentation `0 → S^r → S^(r+1) → P → 0`. -/
theorem exists_matrixPresentation_of_finiteFreeRes_one
    (S : Type) [CommRing S] [IsDomain S]
    (P : Ideal S) (hP_ne : P ≠ ⊥) (hres : FiniteFreeRes S 1 P) :
    Nonempty (MatrixPresentation S P) := by
  obtain ⟨m, n, M, a, hM_inj, hspan_eq, hker_eq, hm⟩ :=
    exists_nat_matrixPresentation_of_finiteFreeRes_one S P hP_ne hres
  subst hm
  exact ⟨⟨n, M, a, hM_inj, hspan_eq, hker_eq⟩⟩

/-- Three-dimensional specialization: a prime ideal `P ≠ ⊥` with `dim(S ⧸ P) = 1` in a
3-dimensional regular local ring `S` admits an `(r + 1) × r` matrix presentation. -/
theorem exists_matrixPresentation_of_dim_three_quot_dim_one
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (hdim : (maximalIdeal S).spanFinrank = 3)
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ ⊥) (hP1 : ringKrullDim (S ⧸ P) = 1) :
    Nonempty (MatrixPresentation S P) := by
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  exact exists_matrixPresentation_of_finiteFreeRes_one S P hP_ne
    (finiteFreeRes_one_of_dim_three_quot_dim_one S hdim P hP1)

#print axioms exists_matrixPresentation_of_finiteFreeRes_one
#print axioms exists_matrixPresentation_of_dim_three_quot_dim_one

end SerreHandoff
