import CohenRamifiedBase
import HilbertBurchTheorem

/-!
# Vanishing of Serre's Intersection Multiplicity for Complete Regular Local Rings of Dimension ≤ 3

This file completes the strict-dimension vanishing theorem for **all** characteristics
(equicharacteristic, unramified mixed-characteristic, and ramified mixed-characteristic)
over any complete regular local ring `S` of dimension `3` (`vanishing_of_dim_three_complete_regularLocal`),
without requiring the caller to supply an ambient unramified ring or hypersurface presentation.

In addition, all prime-ideal branches (zero ideal, height-1 principal ideals, and maximal ideals)
for dimensions `0`, `1`, `2` are verified independently and packaged into
`vanishing_of_dim_le_three_complete_regularLocal`.
-/

namespace SerreHandoff

open IsLocalRing Module TensorProduct Ideal

section RingEquivTransport

private structure TensorQuotData {R' S : Type} [CommRing R'] [CommRing S]
    (e : R' ≃+* S) (P Q : Ideal S) where
  equiv : ((R' ⧸ P.comap e.toRingHom) ⊗[R'] (R' ⧸ Q.comap e.toRingHom)) ≃+
    ((S ⧸ P) ⊗[S] (S ⧸ Q))
  map_smul : ∀ (r : R')
    (z : (R' ⧸ P.comap e.toRingHom) ⊗[R'] (R' ⧸ Q.comap e.toRingHom)),
    equiv (r • z) = e r • equiv z

/-- Additive equivalence of quotient tensor products induced by a ring isomorphism, together with
its semilinearity law. -/
private noncomputable def tensorQuotEquivData {R' S : Type}
    [CommRing R'] [CommRing S] (e : R' ≃+* S) (P Q : Ideal S) :
    TensorQuotData e P Q :=
  let P' : Ideal R' := P.comap e.toRingHom
  let Q' : Ideal R' := Q.comap e.toRingHom
  let qP : (R' ⧸ P') ≃+* (S ⧸ P) :=
    Ideal.quotientEquiv P' P e (Ideal.map_comap_of_surjective e.toRingHom e.surjective P).symm
  let qQ : (R' ⧸ Q') ≃+* (S ⧸ Q) :=
    Ideal.quotientEquiv Q' Q e (Ideal.map_comap_of_surjective e.toRingHom e.surjective Q).symm
  let hmul_P : ∀ (r : R') (x : R' ⧸ P'), qP (r • x) = e r • qP x := fun r x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P (e (r * a)) = Ideal.Quotient.mk P (e r) * Ideal.Quotient.mk P (e a)
    simp only [map_mul]
  let hmul_Q : ∀ (r : R') (y : R' ⧸ Q'), qQ (r • y) = e r • qQ y := fun r y => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk Q (e (r * b)) = Ideal.Quotient.mk Q (e r) * Ideal.Quotient.mk Q (e b)
    simp only [map_mul]
  let hmul_P' : ∀ (s : S) (x : S ⧸ P), qP.symm (s • x) = e.symm s • qP.symm x := fun s x => by
    apply qP.injective
    rw [qP.apply_symm_apply, hmul_P, qP.apply_symm_apply, e.apply_symm_apply]
  let hmul_Q' : ∀ (s : S) (y : S ⧸ Q), qQ.symm (s • y) = e.symm s • qQ.symm y := fun s y => by
    apply qQ.injective
    rw [qQ.apply_symm_apply, hmul_Q, qQ.apply_symm_apply, e.apply_symm_apply]
  letI : Module R' ((S ⧸ P) ⊗[S] (S ⧸ Q)) := Module.compHom ((S ⧸ P) ⊗[S] (S ⧸ Q)) e.toRingHom
  let fwdBilin : (R' ⧸ P') →ₗ[R'] (R' ⧸ Q') →ₗ[R'] ((S ⧸ P) ⊗[S] (S ⧸ Q)) :=
    LinearMap.mk₂ R' (fun x y => (qP x) ⊗ₜ[S] (qQ y))
      (fun x₁ x₂ y => by rw [map_add, add_tmul])
      (fun r x y => by
        rw [hmul_P]
        change (e r • qP x) ⊗ₜ[S] (qQ y) = e r • ((qP x) ⊗ₜ[S] (qQ y))
        rw [smul_tmul'])
      (fun x y₁ y₂ => by rw [map_add, tmul_add])
      (fun r x y => by
        rw [hmul_Q]
        change (qP x) ⊗ₜ[S] (e r • qQ y) = e r • ((qP x) ⊗ₜ[S] (qQ y))
        rw [← smul_tmul, smul_tmul'])
  let fwdLin : ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) →ₗ[R'] ((S ⧸ P) ⊗[S] (S ⧸ Q)) :=
    TensorProduct.lift fwdBilin
  let fwd : ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) →+ ((S ⧸ P) ⊗[S] (S ⧸ Q)) := fwdLin.toAddMonoidHom
  let hfwd : ∀ (u : R' ⧸ P') (v : R' ⧸ Q'), fwd (u ⊗ₜ[R'] v) = qP u ⊗ₜ[S] qQ v := fun u v => by
    change fwdLin (u ⊗ₜ[R'] v) = qP u ⊗ₜ[S] qQ v
    dsimp [fwdLin]
    rfl
  letI : Module S ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) :=
    Module.compHom ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) e.symm.toRingHom
  let bwdBilin : (S ⧸ P) →ₗ[S] (S ⧸ Q) →ₗ[S] ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) :=
    LinearMap.mk₂ S (fun x y => (qP.symm x) ⊗ₜ[R'] (qQ.symm y))
      (fun x₁ x₂ y => by rw [map_add, add_tmul])
      (fun s x y => by
        rw [hmul_P']
        change (e.symm s • qP.symm x) ⊗ₜ[R'] (qQ.symm y) = e.symm s • ((qP.symm x) ⊗ₜ[R'] (qQ.symm y))
        rw [smul_tmul'])
      (fun x y₁ y₂ => by rw [map_add, tmul_add])
      (fun s x y => by
        rw [hmul_Q']
        change (qP.symm x) ⊗ₜ[R'] (e.symm s • qQ.symm y) = e.symm s • ((qP.symm x) ⊗ₜ[R'] (qQ.symm y))
        rw [← smul_tmul, smul_tmul'])
  let bwdLin : ((S ⧸ P) ⊗[S] (S ⧸ Q)) →ₗ[S] ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) :=
    TensorProduct.lift bwdBilin
  let bwd : ((S ⧸ P) ⊗[S] (S ⧸ Q)) →+ ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) := bwdLin.toAddMonoidHom
  let hbwd : ∀ (u : S ⧸ P) (v : S ⧸ Q), bwd (u ⊗ₜ[S] v) = qP.symm u ⊗ₜ[R'] qQ.symm v := fun u v => by
    change bwdLin (u ⊗ₜ[S] v) = qP.symm u ⊗ₜ[R'] qQ.symm v
    dsimp [bwdLin]
    rfl
  let eqv : ((R' ⧸ P') ⊗[R'] (R' ⧸ Q')) ≃+ ((S ⧸ P) ⊗[S] (S ⧸ Q)) :=
    { toFun := fwd
      invFun := bwd
      map_add' := fwd.map_add
      left_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => rw [fwd.map_zero, bwd.map_zero]
        | tmul x y =>
          rw [hfwd x y, hbwd (qP x) (qQ y), qP.symm_apply_apply, qQ.symm_apply_apply]
        | add z₁ z₂ ih₁ ih₂ =>
          rw [map_add, map_add, ih₁, ih₂]
      right_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => rw [bwd.map_zero, fwd.map_zero]
        | tmul x y =>
          rw [hbwd x y, hfwd (qP.symm x) (qQ.symm y), qP.apply_symm_apply, qQ.apply_symm_apply]
        | add z₁ z₂ ih₁ ih₂ =>
          rw [map_add, map_add, ih₁, ih₂] }
  { equiv := eqv
    map_smul := fun r z => by
      change fwd (r • z) = e r • fwd z
      have hlin := fwdLin.map_smul r z
      exact hlin }

lemma length_eq_of_ringEquiv {R' R M' M : Type}
    [CommRing R'] [CommRing R] [AddCommGroup M'] [Module R' M'] [AddCommGroup M] [Module R M]
    (e : R' ≃+* R) (f : M' ≃+ M) (hf : ∀ (r : R') (x : M'), f (r • x) = e r • f x) :
    Module.length R' M' = Module.length R M := by
  let _ : Algebra R' R := e.toRingHom.toAlgebra
  let _ : Module R' M := Module.restrictScalars R' R M
  have _ : IsScalarTower R' R M := IsScalarTower.restrictScalars R' R M
  let fL : M' ≃ₗ[R'] M :=
    { toFun := f
      invFun := f.symm
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add' := f.map_add
      map_smul' := fun r x => hf r x }
  rw [fL.length_eq]
  exact Module.length_eq_of_surjective (S := R') (R := R) (M := M) e.surjective

theorem isFiniteLength_tensorProduct_quot_of_ringEquiv {R' S : Type}
    [CommRing R'] [CommRing S] (e : R' ≃+* S) (P Q : Ideal S)
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) :
    IsFiniteLength R' ((R' ⧸ P.comap e.toRingHom) ⊗[R'] (R' ⧸ Q.comap e.toRingHom)) := by
  rw [← Module.length_ne_top_iff] at hfin ⊢
  let d := tensorQuotEquivData e P Q
  rw [length_eq_of_ringEquiv e d.equiv d.map_smul]
  exact hfin

theorem spanFinrank_maximalIdeal_of_ringEquiv {R' S : Type}
    [CommRing R'] [IsLocalRing R'] [CommRing S] [IsLocalRing S] (e : R' ≃+* S) :
    (maximalIdeal R').spanFinrank = (maximalIdeal S).spanFinrank := by
  rw [← map_ringEquiv_maximalIdeal e, Ideal.spanFinrank_map_eq_of_ringEquiv]

theorem ringKrullDim_quot_comap_of_ringEquiv {R' S : Type}
    [CommRing R'] [CommRing S] (e : R' ≃+* S) (P : Ideal S) :
    ringKrullDim (R' ⧸ P.comap e.toRingHom) = ringKrullDim (S ⧸ P) :=
  ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv (P.comap e.toRingHom) P e
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective P).symm)

end RingEquivTransport

/-- **3D Complete Regular Local Ring Vanishing Theorem (All Characteristics)**:
If `S` is a complete 3-dimensional regular local ring of any characteristic, `P, Q` are prime
ideals such that `(S ⧸ P) ⊗[S] (S ⧸ Q)` has finite length and
`ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S`, then
`Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0`. -/
theorem vanishing_of_dim_three_complete_regularLocal
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : (maximalIdeal S).spanFinrank = 3)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  by_cases hnonram :
      (ringChar (ResidueField S) : S) = 0 ∨
      (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2
  · exact nonramified_complete_regularLocal_vanishing S hnonram P Q hfin hlt
  · push Not at hnonram
    rcases hnonram with ⟨hp_ne, hp_mem⟩
    obtain ⟨A, _, _, _, g, f, hA_unram, hg_max, hg_ne, hf_surj, hker_f, _⟩ :=
      cohen_ramified_lift S hp_ne hp_mem
    let e : (A ⧸ Ideal.span {g}) ≃+* S :=
      (Ideal.quotEquivOfEq hker_f.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
    let S' := A ⧸ Ideal.span {g}
    have hreg' : IsRegularLocalRing S' := IsRegularLocalRing.of_ringEquiv e.symm
    let _ : IsRegularLocalRing S' := hreg'
    have hdim' : (maximalIdeal S').spanFinrank = 3 := by
      rw [spanFinrank_maximalIdeal_of_ringEquiv e, hdim]
    let P' : Ideal S' := P.comap e.toRingHom
    let Q' : Ideal S' := Q.comap e.toRingHom
    have _ : P'.IsPrime := Ideal.IsPrime.comap e.toRingHom
    have _ : Q'.IsPrime := Ideal.IsPrime.comap e.toRingHom
    have hfin' : IsFiniteLength S' ((S' ⧸ P') ⊗[S'] (S' ⧸ Q')) :=
      isFiniteLength_tensorProduct_quot_of_ringEquiv e P Q hfin
    have hlt' : ringKrullDim (S' ⧸ P') + ringKrullDim (S' ⧸ Q') < ringKrullDim S' := by
      rw [ringKrullDim_quot_comap_of_ringEquiv e P, ringKrullDim_quot_comap_of_ringEquiv e Q,
        ringKrullDim_eq_of_ringEquiv e]
      exact hlt
    have hchi' : Module.intersectionMultiplicity S' (S' ⧸ P') (S' ⧸ Q') = 0 :=
      vanishing_of_dim_three_unramified_quotient A (Or.inr hA_unram) g hg_max hg_ne
        hreg' hdim' P' Q' hfin' hlt'
    rw [← OMA.H2Proof.z229 e P Q]
    exact hchi'

section LowDimVerification

/-- Dimension `0`: strict inequality `dim(S/P) + dim(S/Q) < 0` is vacuous for prime ideals. -/
theorem vanishing_of_dim_zero_complete_regularLocal
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : (maximalIdeal S).spanFinrank = 0)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (_ : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  have hS0 : ringKrullDim S = 0 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hdim]
    rfl
  let _ : Nontrivial (S ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr ‹P.IsPrime›.ne_top
  let _ : Nontrivial (S ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr ‹Q.IsPrime›.ne_top
  have hP0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) :=
    ringKrullDim_nonneg_of_nontrivial
  have hQ0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) :=
    ringKrullDim_nonneg_of_nontrivial
  have hsum : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) := by
    simpa using add_le_add hP0 hQ0
  rw [hS0] at hlt
  exact absurd hlt (not_lt_of_ge hsum)

/-- Dimension `1`: every prime pair satisfying `dim(S/P) + dim(S/Q) < 1` must have
`P = maximalIdeal S` and `Q = maximalIdeal S` (closing all prime branches including `⊥` and
maximal/principal ideals). -/
theorem vanishing_of_dim_one_complete_regularLocal
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : (maximalIdeal S).spanFinrank = 1)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (_ : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  have hS1 : ringKrullDim S = 1 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hdim]
    rfl
  obtain ⟨a, ha⟩ :=
    OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1.ringKrullDim_quotient_eq_natCast
      P ‹P.IsPrime›.ne_top
  obtain ⟨b, hb⟩ :=
    OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1.ringKrullDim_quotient_eq_natCast
      Q ‹Q.IsPrime›.ne_top
  have hab : a + b < 1 := by
    rw [ha, hb, hS1] at hlt
    exact_mod_cast hlt
  have ha0 : ringKrullDim (S ⧸ P) = 0 := by
    rw [ha]
    have : a = 0 := by omega
    simp [this]
  have hb0 : ringKrullDim (S ⧸ Q) = 0 := by
    rw [hb]
    have : b = 0 := by omega
    simp [this]
  have hmax_of_zero : ∀ (I : Ideal S) [I.IsPrime],
      ringKrullDim (S ⧸ I) = 0 → I = maximalIdeal S := by
    intro I hI hI0
    by_contra hne
    have hltI : I < maximalIdeal S := lt_of_le_of_ne (le_maximalIdeal hI.ne_top) hne
    obtain ⟨x, hx_m, hxI⟩ := SetLike.exists_of_lt hltI
    let _ : IsDomain (S ⧸ I) := Ideal.Quotient.isDomain I
    let mbar : Ideal (S ⧸ I) := (maximalIdeal S).map (Ideal.Quotient.mk I)
    have hker_le : RingHom.ker (Ideal.Quotient.mk I) ≤ maximalIdeal S := by
      rw [Ideal.mk_ker]
      exact le_maximalIdeal hI.ne_top
    have hmbar_max : mbar.IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker_le
    have hm_ne_bot : (⊥ : Ideal (S ⧸ I)) < mbar := by
      refine lt_of_le_of_ne bot_le fun heq => ?_
      have hxbar : Ideal.Quotient.mk I x ∈ mbar := Ideal.mem_map_of_mem _ hx_m
      have h0 : Ideal.Quotient.mk I x = 0 := by
        rw [← heq] at hxbar
        exact hxbar
      exact hxI (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let p0 : PrimeSpectrum (S ⧸ I) := ⟨⊥, Ideal.isPrime_bot⟩
    let p1 : PrimeSpectrum (S ⧸ I) := ⟨mbar, hmbar_max.isPrime⟩
    have hp_lt : p0 < p1 := hm_ne_bot
    let c : LTSeries (PrimeSpectrum (S ⧸ I)) :=
      { length := 1
        toFun := fun i => if i = 0 then p0 else p1
        step := fun i => by
          fin_cases i
          exact hp_lt }
    have h1_le : (1 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ I) := by
      change ((c.length : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (S ⧸ I))
      rw [Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun s : LTSeries (PrimeSpectrum (S ⧸ I)) => (s.length : ℕ∞)) c)
    rw [hI0] at h1_le
    exact absurd h1_le (by decide)
  have hPmax : P = maximalIdeal S := hmax_of_zero P ha0
  have hQmax : Q = maximalIdeal S := hmax_of_zero Q hb0
  obtain ⟨x, hx_m, hx2⟩ := SetLike.not_le_iff_exists.mp (maximalIdeal_not_le_sq hdim)
  have hx0 : x ≠ 0 := fun h0 => hx2 (h0 ▸ Ideal.zero_mem _)
  have hreg_q := (isRegularLocalRing_quotient_span_singleton hdim hx_m hx2).1
  have hPQ : (P ⊔ Q).radical = maximalIdeal S := by
    rw [hPmax, hQmax, sup_idem, (maximalIdeal.isMaximal S).isPrime.radical]
  exact SerreH4Proof.serre_h4_main S x hx_m hx0 hreg_q P Q
    (hPmax ▸ hx_m) (hQmax ▸ hx_m) hPQ

/-- Dimension `2`: covers all prime ideals (zero ideal `⊥`, height-1 principal ideals, and
maximal ideals) in all characteristics. -/
theorem vanishing_of_dim_two_complete_regularLocal
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : (maximalIdeal S).spanFinrank = 2)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  by_cases hnonram :
      (ringChar (ResidueField S) : S) = 0 ∨
      (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2
  · exact nonramified_complete_regularLocal_vanishing S hnonram P Q hfin hlt
  · push Not at hnonram
    rcases hnonram with ⟨hp_ne, hp_mem⟩
    obtain ⟨A, _, _, _, g, f, hA_unram, hg_max, hg_ne, hf_surj, hker_f, _⟩ :=
      cohen_ramified_lift S hp_ne hp_mem
    let e : (A ⧸ Ideal.span {g}) ≃+* S :=
      (Ideal.quotEquivOfEq hker_f.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
    let S' := A ⧸ Ideal.span {g}
    have hreg' : IsRegularLocalRing S' := IsRegularLocalRing.of_ringEquiv e.symm
    let _ : IsRegularLocalRing S' := hreg'
    let _ : IsDomain S' := isDomain_of_isRegularLocalRing S'
    let _ : UniqueFactorizationMonoid S' := regularLocal_ufd S'
    have hdim' : (maximalIdeal S').spanFinrank = 2 := by
      rw [spanFinrank_maximalIdeal_of_ringEquiv e, hdim]
    let P' : Ideal S' := P.comap e.toRingHom
    let Q' : Ideal S' := Q.comap e.toRingHom
    have _ : P'.IsPrime := Ideal.IsPrime.comap e.toRingHom
    have _ : Q'.IsPrime := Ideal.IsPrime.comap e.toRingHom
    have hfin' : IsFiniteLength S' ((S' ⧸ P') ⊗[S'] (S' ⧸ Q')) :=
      isFiniteLength_tensorProduct_quot_of_ringEquiv e P Q hfin
    have hlt' : ringKrullDim (S' ⧸ P') + ringKrullDim (S' ⧸ Q') < ringKrullDim S' := by
      rw [ringKrullDim_quot_comap_of_ringEquiv e P, ringKrullDim_quot_comap_of_ringEquiv e Q,
        ringKrullDim_eq_of_ringEquiv e]
      exact hlt
    have hchi' : Module.intersectionMultiplicity S' (S' ⧸ P') (S' ⧸ Q') = 0 := by
      by_cases hprinc : P'.IsPrincipal ∨ Q'.IsPrincipal
      · exact vanishing_of_isPrincipal_unramified_quotient A (Or.inr hA_unram) g hg_max hg_ne
          hreg' P' Q' hprinc hfin' hlt'
      · push Not at hprinc
        rcases hprinc with ⟨hPn, hQn⟩
        have hS'2 : ringKrullDim S' = 2 := by
          rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S'), hdim']
          rfl
        have hm_ht : (maximalIdeal S').height = 2 := by
          have h1 : ((maximalIdeal S').height : WithBot ℕ∞) = (2 : WithBot ℕ∞) := by
            rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hS'2]
          exact WithBot.coe_inj.mp h1
        have hm_fh : (maximalIdeal S').FiniteHeight := by
          rw [Ideal.finiteHeight_iff]
          right
          exact hm_ht ▸ WithTop.coe_ne_top
        have hmax_of_not_princ : ∀ (I : Ideal S') [I.IsPrime], ¬ I.IsPrincipal → I = maximalIdeal S' := by
          intro I hI hIn
          have hI_ge2 : (2 : ℕ∞) ≤ I.height := two_le_height_of_not_isPrincipal I hIn
          by_contra hne
          have hI_lt : I < maximalIdeal S' := lt_of_le_of_ne (le_maximalIdeal hI.ne_top) hne
          have hI_lt2 : I.height < 2 := by
            rw [← hm_ht]
            exact Ideal.height_strict_mono_of_isPrime_of_isPrime hI_lt
          exact absurd (hI_ge2.trans_lt hI_lt2) (lt_irrefl _)
        have hPmax : P' = maximalIdeal S' := hmax_of_not_princ P' hPn
        have hQmax : Q' = maximalIdeal S' := hmax_of_not_princ Q' hQn
        obtain ⟨x, hx_m, hx2⟩ := SetLike.not_le_iff_exists.mp (maximalIdeal_not_le_sq hdim')
        have hx0 : x ≠ 0 := fun h0 => hx2 (h0 ▸ Ideal.zero_mem _)
        have hreg_q := (isRegularLocalRing_quotient_span_singleton hdim' hx_m hx2).1
        have hPQ : (P' ⊔ Q').radical = maximalIdeal S' := by
          rw [hPmax, hQmax, sup_idem, (maximalIdeal.isMaximal S').isPrime.radical]
        exact SerreH4Proof.serre_h4_main S' x hx_m hx0 hreg_q P' Q'
          (hPmax ▸ hx_m) (hQmax ▸ hx_m) hPQ
    rw [← OMA.H2Proof.z229 e P Q]
    exact hchi'

/-- Unified vanishing theorem for all complete regular local rings of dimension `≤ 3` in all
characteristics. -/
theorem vanishing_of_dim_le_three_complete_regularLocal
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : (maximalIdeal S).spanFinrank ≤ 3)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  rcases Nat.le_iff_lt_or_eq.mp hdim with hlt3 | hd3
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt3) with hlt2 | hd2
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hlt1 | hd1
      · have hd0 : (maximalIdeal S).spanFinrank = 0 := Nat.lt_one_iff.mp hlt1
        exact vanishing_of_dim_zero_complete_regularLocal S hd0 P Q hfin hlt
      · exact vanishing_of_dim_one_complete_regularLocal S hd1 P Q hfin hlt
    · exact vanishing_of_dim_two_complete_regularLocal S hd2 P Q hfin hlt
  · exact vanishing_of_dim_three_complete_regularLocal S hd3 P Q hfin hlt

end LowDimVerification

#print axioms length_eq_of_ringEquiv
#print axioms isFiniteLength_tensorProduct_quot_of_ringEquiv
#print axioms spanFinrank_maximalIdeal_of_ringEquiv
#print axioms ringKrullDim_quot_comap_of_ringEquiv
#print axioms vanishing_of_dim_three_complete_regularLocal
#print axioms vanishing_of_dim_zero_complete_regularLocal
#print axioms vanishing_of_dim_one_complete_regularLocal
#print axioms vanishing_of_dim_two_complete_regularLocal
#print axioms vanishing_of_dim_le_three_complete_regularLocal

end SerreHandoff
