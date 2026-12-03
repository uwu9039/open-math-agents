import HypersurfaceLift
import UnramifiedVanishing

open IsLocalRing Ideal TensorProduct Function OMA.H2Proof
  OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1

namespace SerreHandoff

private noncomputable def quotient_mk_comap_ringEquiv {A : Type} [CommRing A]
    (I : Ideal A) (Q : Ideal (A ⧸ I)) :
    (A ⧸ Q.comap (Ideal.Quotient.mk I)) ≃+* ((A ⧸ I) ⧸ Q) := by
  let g : A →+* ((A ⧸ I) ⧸ Q) := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk I)
  have hsurj : Function.Surjective g :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker g = Q.comap (Ideal.Quotient.mk I) := by
    ext x
    simp [g, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private noncomputable def quotient_mk_comap_linearEquiv {A : Type} [CommRing A]
    (I : Ideal A) (Q : Ideal (A ⧸ I)) :
    (A ⧸ Q.comap (Ideal.Quotient.mk I)) ≃ₗ[A] ((A ⧸ I) ⧸ Q) :=
  let e := quotient_mk_comap_ringEquiv I Q
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk Q (Ideal.Quotient.mk I (a * b)) =
        a • Ideal.Quotient.mk Q (Ideal.Quotient.mk I b)
      rw [map_mul]
      change (Ideal.Quotient.mk I a) • Ideal.Quotient.mk Q (Ideal.Quotient.mk I b) =
        a • Ideal.Quotient.mk Q (Ideal.Quotient.mk I b)
      exact (algebraMap_smul (A ⧸ I) a (Ideal.Quotient.mk Q (Ideal.Quotient.mk I b))).symm }

private noncomputable def quotientLiftTensorEquiv {A : Type} [CommRing A] (f : A)
    (P : Ideal (A ⧸ Ideal.span {f})) (Pt : Ideal A)
    (hP : Pt ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f}))) :
    ((A ⧸ Ideal.span {f}) ⧸ P) ≃ₗ[(A ⧸ Ideal.span {f})]
      ((A ⧸ Ideal.span {f}) ⊗[A] (A ⧸ Pt)) := by
  let If : Ideal A := Ideal.span {f}
  let π : A →+* (A ⧸ If) := Ideal.Quotient.mk If
  have hPt_le : Pt ≤ P.comap π := hP ▸ le_sup_left
  let toBase : (A ⧸ If) →ₗ[(A ⧸ If)] ((A ⧸ If) ⊗[A] (A ⧸ Pt)) :=
    { toFun := fun s => s ⊗ₜ[A] (1 : A ⧸ Pt)
      map_add' := fun s₁ s₂ => TensorProduct.add_tmul s₁ s₂ 1
      map_smul' := fun r s => by
        change (r * s) ⊗ₜ[A] (1 : A ⧸ Pt) = r • (s ⊗ₜ[A] (1 : A ⧸ Pt))
        rw [← smul_eq_mul, TensorProduct.smul_tmul'] }
  have hker_toBase : P ≤ LinearMap.ker toBase := by
    intro s hs
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    have ha : a ∈ Pt ⊔ If := hP.symm ▸ hs
    obtain ⟨p, hp, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
    have hπeq : π (p + b) = algebraMap A (A ⧸ If) p := by
      change Ideal.Quotient.mk If (p + b) = Ideal.Quotient.mk If p
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
    rw [LinearMap.mem_ker]
    change π (p + b) ⊗ₜ[A] (1 : A ⧸ Pt) = 0
    rw [hπeq, ← mul_one (algebraMap A (A ⧸ If) p), ← Algebra.smul_def, TensorProduct.smul_tmul]
    have hp1 : p • (1 : A ⧸ Pt) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [hp1, TensorProduct.tmul_zero]
  let fwd : ((A ⧸ If) ⧸ P) →ₗ[(A ⧸ If)] ((A ⧸ If) ⊗[A] (A ⧸ Pt)) :=
    Submodule.liftQ P toBase hker_toBase
  let φ0_base : A →ₗ[A] ((A ⧸ If) ⧸ P) :=
    { toFun := fun a => Ideal.Quotient.mk P (π a)
      map_add' := fun a₁ a₂ => by simp [map_add]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply]
        change Ideal.Quotient.mk P (π (r * a)) = r • Ideal.Quotient.mk P (π a)
        rw [map_mul]
        change (Ideal.Quotient.mk If r) • Ideal.Quotient.mk P (π a) =
          r • Ideal.Quotient.mk P (π a)
        exact (algebraMap_smul (A ⧸ If) r (Ideal.Quotient.mk P (π a))).symm }
  have hker_φ0 : Pt ≤ LinearMap.ker φ0_base := fun a ha => by
    rw [LinearMap.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hPt_le ha)
  let φ0 : (A ⧸ Pt) →ₗ[A] ((A ⧸ If) ⧸ P) := Submodule.liftQ Pt φ0_base hker_φ0
  let φA : (A ⧸ If) →ₗ[A] ((A ⧸ Pt) →ₗ[A] ((A ⧸ If) ⧸ P)) :=
    { toFun := fun s =>
        { toFun := fun x => s • φ0 x
          map_add' := fun x₁ x₂ => by rw [map_add, smul_add]
          map_smul' := fun a x => by
            rw [map_smul]
            change s • ((algebraMap A (A ⧸ If) a) • φ0 x) =
              (algebraMap A (A ⧸ If) a) • (s • φ0 x)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun s₁ s₂ => by
        apply LinearMap.ext
        intro x
        simp [add_smul]
      map_smul' := fun a s => by
        apply LinearMap.ext
        intro x
        simp only [RingHom.id_apply]
        change (algebraMap A (A ⧸ If) a * s) • φ0 x = (algebraMap A (A ⧸ If) a) • (s • φ0 x)
        rw [mul_smul] }
  let bwdA : ((A ⧸ If) ⊗[A] (A ⧸ Pt)) →ₗ[A] ((A ⧸ If) ⧸ P) := TensorProduct.lift φA
  let bwd : ((A ⧸ If) ⊗[A] (A ⧸ Pt)) →ₗ[(A ⧸ If)] ((A ⧸ If) ⧸ P) :=
    { toFun := bwdA
      map_add' := map_add bwdA
      map_smul' := fun r t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul s x =>
          change bwdA ((r * s) ⊗ₜ[A] x) = r • bwdA (s ⊗ₜ[A] x)
          change (r * s) • φ0 x = r • (s • φ0 x)
          rw [mul_smul]
        | add t₁ t₂ ih₁ ih₂ =>
          simp only [RingHom.id_apply, map_add, smul_add] at ih₁ ih₂ ⊢
          rw [ih₁, ih₂] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | tmul s x =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hbwd : bwd (s ⊗ₜ[A] Ideal.Quotient.mk Pt a) = s • Ideal.Quotient.mk P (π a) := rfl
      change fwd (bwd (s ⊗ₜ[A] Ideal.Quotient.mk Pt a)) = s ⊗ₜ[A] Ideal.Quotient.mk Pt a
      rw [hbwd]
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hsm : π b • Ideal.Quotient.mk P (π a) = Ideal.Quotient.mk P (π (b * a)) := by
        change Ideal.Quotient.mk P (π b * π a) = Ideal.Quotient.mk P (π (b * a))
        rw [← map_mul]
      rw [hsm]
      have hfwd : fwd (Ideal.Quotient.mk P (π (b * a))) = π (b * a) ⊗ₜ[A] (1 : A ⧸ Pt) := rfl
      rw [hfwd, map_mul]
      change (π b * algebraMap A (A ⧸ If) a) ⊗ₜ[A] (1 : A ⧸ Pt) =
        π b ⊗ₜ[A] Ideal.Quotient.mk Pt a
      rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      change π b ⊗ₜ[A] (a • (1 : A ⧸ Pt)) = π b ⊗ₜ[A] Ideal.Quotient.mk Pt a
      rw [Algebra.smul_def, mul_one]
      rfl
  · apply LinearMap.ext
    intro s
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s'
    change bwd (fwd (Ideal.Quotient.mk P (π a))) = Ideal.Quotient.mk P (π a)
    have hfwd : fwd (Ideal.Quotient.mk P (π a)) = π a ⊗ₜ[A] (1 : A ⧸ Pt) := rfl
    rw [hfwd]
    have hbwd : bwd (π a ⊗ₜ[A] (1 : A ⧸ Pt)) = π a • (1 : (A ⧸ If) ⧸ P) := rfl
    rw [hbwd]
    change Ideal.Quotient.mk P (π a * 1) = Ideal.Quotient.mk P (π a)
    rw [mul_one]

/-- Finite-length check on the cyclic prime-quotient lift side. -/
theorem unramified_primeLift_isFiniteLength (A : Type) [CommRing A]
    (f : A) (P Q : Ideal (A ⧸ Ideal.span {f}))
    (Pt : Ideal A)
    (hP : Pt ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})))
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q))) :
    IsFiniteLength A ((A ⧸ Pt) ⊗[A] (A ⧸ Q.comap (Ideal.Quotient.mk (Ideal.span {f})))) := by
  let S := A ⧸ Ideal.span {f}
  let π : A →+* S := Ideal.Quotient.mk (Ideal.span {f})
  let Qt := Q.comap π
  let eP : (S ⧸ P) ≃ₗ[S] (S ⊗[A] (A ⧸ Pt)) := quotientLiftTensorEquiv f P Pt hP
  let eQ : (A ⧸ Qt) ≃ₗ[A] (S ⧸ Q) := quotient_mk_comap_linearEquiv (Ideal.span {f}) Q
  have hfin1 : IsFiniteLength S ((S ⧸ Q) ⊗[S] (S ⊗[A] (A ⧸ Pt))) := by
    let eSwap : ((S ⧸ P) ⊗[S] (S ⧸ Q)) ≃ₗ[S] ((S ⧸ Q) ⊗[S] (S ⊗[A] (A ⧸ Pt))) :=
      (TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).trans (eP.lTensor (S ⧸ Q))
    rw [← Module.length_ne_top_iff] at hfin ⊢
    rwa [← eSwap.length_eq]
  have hfin2 : IsFiniteLength A ((S ⧸ Q) ⊗[A] (A ⧸ Pt)) :=
    (hypersurfaceLift_isFiniteLength_iff A f (A ⧸ Pt) (S ⧸ Q)).mp hfin1
  let eFinal : ((S ⧸ Q) ⊗[A] (A ⧸ Pt)) ≃ₗ[A] ((A ⧸ Pt) ⊗[A] (A ⧸ Qt)) :=
    (TensorProduct.comm A (S ⧸ Q) (A ⧸ Pt)).trans (eQ.symm.lTensor (A ⧸ Pt))
  change IsFiniteLength A ((A ⧸ Pt) ⊗[A] (A ⧸ Qt))
  rw [← Module.length_ne_top_iff] at hfin2 ⊢
  rwa [← eFinal.length_eq]

/-- Strict Krull dimension inequality check on the cyclic prime-quotient lift side. -/
theorem unramified_primeLift_dim_lt (A : Type) [CommRing A] [IsRegularLocalRing A]
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (Pt : Ideal A) [Pt.IsPrime] (hfP : f ∉ Pt)
    (hP : Pt ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    ringKrullDim (A ⧸ Pt) +
      ringKrullDim (A ⧸ Q.comap (Ideal.Quotient.mk (Ideal.span {f}))) < ringKrullDim A := by
  let _ : IsDomain A := isDomain_of_isRegularLocalRing A
  let If : Ideal A := Ideal.span {f}
  let S := A ⧸ If
  let π : A →+* S := Ideal.Quotient.mk If
  have hIf_le : If ≤ maximalIdeal A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_max)
  have hIf_ne : If ≠ ⊤ := fun h => (maximalIdeal.isMaximal A).ne_top (top_unique (h ▸ hIf_le))
  let _ : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hIf_ne
  let _ : IsLocalRing S := z36 If
  have hf_nzd : f ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr hf_ne
  have hSA : ringKrullDim S + 1 = ringKrullDim A :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hf_nzd hf_max
  let _ : IsLocalRing (A ⧸ Pt) := z36 Pt
  let fbar : A ⧸ Pt := Ideal.Quotient.mk Pt f
  have hfbar_ne : fbar ≠ 0 := fun h => hfP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hfbar_nzd : fbar ∈ nonZeroDivisors (A ⧸ Pt) := mem_nonZeroDivisors_of_ne_zero hfbar_ne
  have hfbar_max : fbar ∈ maximalIdeal (A ⧸ Pt) := by
    have hm : (maximalIdeal (A ⧸ Pt)).comap (Ideal.Quotient.mk Pt) = maximalIdeal A :=
      eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    change f ∈ (maximalIdeal (A ⧸ Pt)).comap (Ideal.Quotient.mk Pt)
    rw [hm]
    exact hf_max
  have h1 : ringKrullDim ((A ⧸ Pt) ⧸ span {fbar}) + 1 = ringKrullDim (A ⧸ Pt) :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hfbar_nzd hfbar_max
  have heqP1 : ((A ⧸ Pt) ⧸ span {fbar}) ≃+* (A ⧸ (Pt ⊔ If)) := by
    let g : A →+* (A ⧸ Pt) ⧸ span {fbar} :=
      (Ideal.Quotient.mk (span {fbar})).comp (Ideal.Quotient.mk Pt)
    have hsurj : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker : RingHom.ker g = Pt ⊔ If := by
      ext x
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hxPt : x - f * r ∈ Pt := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
          exact sub_eq_zero.mpr hq
        have hmem : (x - f * r) + f * r ∈ Pt ⊔ If :=
          Ideal.add_mem _ (mem_sup_left hxPt) (mem_sup_right (mem_span_singleton.mpr ⟨r, rfl⟩))
        simpa using hmem
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨r, rfl⟩ := mem_span_singleton.mp hb
        refine ⟨Ideal.Quotient.mk Pt r, ?_⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul]
    exact ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm
  have heqP2 : (A ⧸ (Pt ⊔ If)) ≃+* (S ⧸ P) :=
    (Ideal.quotEquivOfEq hP).trans (quotient_mk_comap_ringEquiv If P)
  have hSP : ringKrullDim (S ⧸ P) + 1 = ringKrullDim (A ⧸ Pt) := by
    rw [← ringKrullDim_eq_of_ringEquiv (heqP1.trans heqP2)]
    exact h1
  let Qt := Q.comap π
  have hSQ : ringKrullDim (A ⧸ Qt) = ringKrullDim (S ⧸ Q) :=
    ringKrullDim_eq_of_ringEquiv (quotient_mk_comap_ringEquiv If Q)
  obtain ⟨dA, hdA⟩ := ringKrullDim_quotient_eq_natCast (⊥ : Ideal A) bot_ne_top
  have hdA' : ringKrullDim A = (dA : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A), hdA]
  obtain ⟨dS, hdS⟩ := ringKrullDim_quotient_eq_natCast If hIf_ne
  obtain ⟨dp, hdp⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨dpt, hdpt⟩ := ringKrullDim_quotient_eq_natCast Pt ‹Pt.IsPrime›.ne_top
  obtain ⟨dq, hdq⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
  have hdq' : ringKrullDim (A ⧸ Qt) = (dq : WithBot ℕ∞) := by
    rw [hSQ, hdq]
  rw [hdS, hdA'] at hSA
  rw [hdp, hdpt] at hSP
  rw [hdp, hdq, hdS] at hlt
  rw [hdpt, hdq', hdA']
  have hSA_nat : dS + 1 = dA := by exact_mod_cast hSA
  have hSP_nat : dp + 1 = dpt := by exact_mod_cast hSP
  have hlt_nat : dp + dq < dS := by exact_mod_cast hlt
  have hgoal_nat : dpt + dq < dA := by omega
  exact_mod_cast hgoal_nat

/-- Vanishing on a regular hypersurface quotient `S = A ⧸ (f)` of a complete
non-ramified regular local ring `A`, whenever the left prime `P` admits a cyclic prime lift `Pt`
(`f ∉ Pt`, `Pt ⊔ (f) = P.comap π`). -/
theorem vanishing_of_unramified_primeLift (A : Type) [CommRing A] [IsRegularLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (hnonram : (ringChar (ResidueField A) : A) = 0 ∨
      (ringChar (ResidueField A) : A) ∉ maximalIdeal A ^ 2)
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (_hregS : IsRegularLocalRing (A ⧸ Ideal.span {f}))
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (Pt : Ideal A) [Pt.IsPrime] (hfP : f ∉ Pt)
    (hP : Pt ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})))
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q)))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    Module.intersectionMultiplicity (A ⧸ Ideal.span {f})
      ((A ⧸ Ideal.span {f}) ⧸ P) ((A ⧸ Ideal.span {f}) ⧸ Q) = 0 := by
  let _ : IsDomain A := isDomain_of_isRegularLocalRing A
  have hf_nzd : f ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr hf_ne
  let S := A ⧸ Ideal.span {f}
  let π : A →+* S := Ideal.Quotient.mk (Ideal.span {f})
  let Qt : Ideal A := Q.comap π
  have _ : Qt.IsPrime := Ideal.IsPrime.comap π
  let eP : (S ⧸ P) ≃ₗ[S] (S ⊗[A] (A ⧸ Pt)) := quotientLiftTensorEquiv f P Pt hP
  let eQ : (A ⧸ Qt) ≃ₗ[A] (S ⧸ Q) := quotient_mk_comap_linearEquiv (Ideal.span {f}) Q
  have hPt_reg : ∀ z : A ⧸ Pt, f • z = 0 → z = 0 := fun z hz => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hmem : f * a ∈ Pt := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Algebra.smul_def] using hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((‹Pt.IsPrime›.mem_or_mem hmem).resolve_left hfP)
  have hchi1 : Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) =
      Module.intersectionMultiplicity A (S ⧸ Q) (A ⧸ Pt) := by
    rw [z72 (R := S)]
    exact hypersurfaceLift_intersectionMultiplicity_eq_of_equiv A f hf_nzd
      (A ⧸ Pt) (S ⧸ P) (S ⧸ Q) hPt_reg eP
  have hchi2 : Module.intersectionMultiplicity A (S ⧸ Q) (A ⧸ Pt) =
      Module.intersectionMultiplicity A (A ⧸ Pt) (A ⧸ Qt) := by
    rw [← intersectionMultiplicity_congr_left eQ (A ⧸ Pt)]
    exact z72 (R := A) (M := A ⧸ Qt) (N := A ⧸ Pt)
  have hfinA : IsFiniteLength A ((A ⧸ Pt) ⊗[A] (A ⧸ Qt)) :=
    unramified_primeLift_isFiniteLength A f P Q Pt hP hfin
  have hltA : ringKrullDim (A ⧸ Pt) + ringKrullDim (A ⧸ Qt) < ringKrullDim A :=
    unramified_primeLift_dim_lt A f hf_max hf_ne P Q Pt hfP hP hlt
  rw [hchi1, hchi2]
  exact nonramified_complete_regularLocal_vanishing A hnonram Pt Qt hfinA hltA

/-- Symmetric version when the right prime `Q` admits a cyclic prime lift `Qt`. -/
theorem vanishing_of_unramified_primeLift_right (A : Type) [CommRing A] [IsRegularLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (hnonram : (ringChar (ResidueField A) : A) = 0 ∨
      (ringChar (ResidueField A) : A) ∉ maximalIdeal A ^ 2)
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (_hregS : IsRegularLocalRing (A ⧸ Ideal.span {f}))
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (Qt : Ideal A) [Qt.IsPrime] (hfQ : f ∉ Qt)
    (hQ : Qt ⊔ Ideal.span {f} = Q.comap (Ideal.Quotient.mk (Ideal.span {f})))
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q)))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    Module.intersectionMultiplicity (A ⧸ Ideal.span {f})
      ((A ⧸ Ideal.span {f}) ⧸ P) ((A ⧸ Ideal.span {f}) ⧸ Q) = 0 := by
  let S := A ⧸ Ideal.span {f}
  have hfin_sw : IsFiniteLength S ((S ⧸ Q) ⊗[S] (S ⧸ P)) := by
    rw [← Module.length_ne_top_iff] at hfin ⊢
    rwa [← (TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).length_eq]
  have hlt_sw : ringKrullDim (S ⧸ Q) + ringKrullDim (S ⧸ P) < ringKrullDim S := by
    rwa [add_comm]
  rw [z72 (R := S)]
  exact vanishing_of_unramified_primeLift A hnonram f hf_max hf_ne _hregS Q P Qt hfQ hQ hfin_sw hlt_sw

/-- Krull-intersection criterion: if `f ∈ maximalIdeal A` is regular on `A ⧸ I` and
`I ⊔ (f) = P.comap π` for a prime `P` of `A ⧸ (f)`, then `I` is prime and `f ∉ I`. -/
theorem isPrime_lift_of_regular_mod {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (f : A) (hf_max : f ∈ maximalIdeal A)
    (P : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime]
    (I : Ideal A) (hsup : I ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})))
    (hf_reg : ∀ z : A ⧸ I, f • z = 0 → z = 0) :
    I.IsPrime ∧ f ∉ I := by
  let π : A →+* (A ⧸ Ideal.span {f}) := Ideal.Quotient.mk (Ideal.span {f})
  have hI_ne : I ≠ ⊤ := fun h =>
    (Ideal.IsPrime.comap π (hK := ‹P.IsPrime›)).ne_top (top_unique (hsup ▸ h ▸ le_sup_left))
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let _ : IsLocalRing (A ⧸ I) := z36 I
  have hfI : f ∉ I := fun hf => by
    have h0 : f • (1 : A ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
    exact one_ne_zero (hf_reg 1 h0)
  refine ⟨⟨hI_ne, ?_⟩, hfI⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  let B := A ⧸ I
  let aB : B := Ideal.Quotient.mk I a
  let bB : B := Ideal.Quotient.mk I b
  let fB : B := Ideal.Quotient.mk I f
  have ha0 : aB ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hb0 : bB ≠ 0 := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hab0 : aB * bB = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hab
  have hfB_reg : ∀ z : B, fB * z = 0 → z = 0 := fun z hz =>
    hf_reg z (by simpa [Algebra.smul_def] using hz)
  have heqMod : (B ⧸ span {fB}) ≃+* ((A ⧸ Ideal.span {f}) ⧸ P) := by
    let g : A →+* (B ⧸ span {fB}) :=
      (Ideal.Quotient.mk (span {fB})).comp (Ideal.Quotient.mk I)
    have hsurj : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker : RingHom.ker g = I ⊔ Ideal.span {f} := by
      ext x
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hxI : x - f * r ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
          exact sub_eq_zero.mpr hq
        have hmem : (x - f * r) + f * r ∈ I ⊔ Ideal.span {f} :=
          Ideal.add_mem _ (mem_sup_left hxI) (mem_sup_right (mem_span_singleton.mpr ⟨r, rfl⟩))
        simpa using hmem
      · intro hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
        refine ⟨Ideal.Quotient.mk I r, ?_⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, map_mul]
    exact ((RingHom.quotientKerEquivOfSurjective hsurj).symm.trans
      (Ideal.quotEquivOfEq (hker.trans hsup))).trans (quotient_mk_comap_ringEquiv _ P)
  have hmod_mul : ∀ x y : B, x * y = 0 → x ∈ span {fB} ∨ y ∈ span {fB} := by
    intro x y hxy
    have h0 : heqMod (Ideal.Quotient.mk (span {fB}) x) *
        heqMod (Ideal.Quotient.mk (span {fB}) y) = 0 := by
      rw [← map_mul, ← map_mul, hxy, map_zero, map_zero]
    rcases mul_eq_zero.mp h0 with hx0 | hy0
    · left
      exact Ideal.Quotient.eq_zero_iff_mem.mp (heqMod.injective (hx0.trans (map_zero _).symm))
    · right
      exact Ideal.Quotient.eq_zero_iff_mem.mp (heqMod.injective (hy0.trans (map_zero _).symm))
  have step_split : ∀ k : ℕ, ∃ i j : ℕ, k = i + j ∧
      ∃ x y : B, aB = fB ^ i * x ∧ bB = fB ^ j * y ∧ x * y = 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, 0, rfl, aB, bB, by simp, by simp, hab0⟩
    | succ k ih =>
      obtain ⟨i, j, hkj, x, y, hx, hy, hxy⟩ := ih
      rcases hmod_mul x y hxy with hxmod | hymod
      · obtain ⟨x', hx'⟩ := mem_span_singleton.mp hxmod
        have hxy' : x' * y = 0 := hfB_reg (x' * y) (by
          calc fB * (x' * y) = (fB * x') * y := by ring
            _ = x * y := by rw [← hx']
            _ = 0 := hxy)
        refine ⟨i + 1, j, by omega, x', y, ?_, hy, hxy'⟩
        rw [hx, hx', pow_succ]
        ring
      · obtain ⟨y', hy'⟩ := mem_span_singleton.mp hymod
        have hxy' : x * y' = 0 := hfB_reg (x * y') (by
          calc fB * (x * y') = x * (fB * y') := by ring
            _ = x * y := by rw [← hy']
            _ = 0 := hxy)
        refine ⟨i, j + 1, by omega, x, y', hx, ?_, hxy'⟩
        rw [hy, hy', pow_succ]
        ring
  have hfB_max : fB ∈ maximalIdeal B := by
    have hm : (maximalIdeal B).comap (Ideal.Quotient.mk I) = maximalIdeal A :=
      eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    change f ∈ (maximalIdeal B).comap (Ideal.Quotient.mk I)
    rw [hm]
    exact hf_max
  have hJf_ne : span ({fB} : Set B) ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal B).ne_top
      (top_unique (h ▸ span_le.mpr (Set.singleton_subset_iff.mpr hfB_max)))
  have hkrull : ⨅ n : ℕ, span ({fB} : Set B) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (span {fB}) hJf_ne
  have ha_not : ∃ m : ℕ, aB ∉ span ({fB} : Set B) ^ m := by
    by_contra hall
    push Not at hall
    have ha_bot : aB ∈ (⊥ : Ideal B) := hkrull ▸ Ideal.mem_iInf.mpr hall
    exact ha0 (Ideal.mem_bot.mp ha_bot)
  have hb_not : ∃ r : ℕ, bB ∉ span ({fB} : Set B) ^ r := by
    by_contra hall
    push Not at hall
    have hb_bot : bB ∈ (⊥ : Ideal B) := hkrull ▸ Ideal.mem_iInf.mpr hall
    exact hb0 (Ideal.mem_bot.mp hb_bot)
  obtain ⟨m, hm⟩ := ha_not
  obtain ⟨r, hr⟩ := hb_not
  let n := max m r
  obtain ⟨i, j, hij, x, y, hx, hy, _⟩ := step_split (2 * n)
  have hpow : ∀ t (w : B), fB ^ t * w ∈ span ({fB} : Set B) ^ t := fun t w => by
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr ⟨w, rfl⟩
  rcases le_or_gt n i with hni | hni
  · have hmem : aB ∈ span ({fB} : Set B) ^ m :=
      Ideal.pow_le_pow_right (le_trans (le_max_left m r) hni) (hx ▸ hpow i x)
    exact hm hmem
  · have hnj : n ≤ j := by omega
    have hmem : bB ∈ span ({fB} : Set B) ^ r :=
      Ideal.pow_le_pow_right (le_trans (le_max_right m r) hnj) (hy ▸ hpow j y)
    exact hr hmem

/-- Zero prime ideal always lifts to the zero prime ideal when `A` is a domain and `f ≠ 0`. -/
theorem exists_primeLift_of_eq_bot {A : Type} [CommRing A] [IsDomain A]
    (f : A) (hf_ne : f ≠ 0) :
    ∃ Pt : Ideal A, Pt.IsPrime ∧ f ∉ Pt ∧
      Pt ⊔ Ideal.span {f} = (⊥ : Ideal (A ⧸ Ideal.span {f})).comap
        (Ideal.Quotient.mk (Ideal.span {f})) := by
  refine ⟨⊥, Ideal.isPrime_bot, ?_, ?_⟩
  · simpa [Ideal.mem_bot] using hf_ne
  · ext x
    simp [Ideal.Quotient.eq_zero_iff_mem]

/-- Any principal prime ideal of the regular hypersurface quotient `S = A ⧸ (f)` admits a
cyclic prime lift `Pt` in `A`. -/
theorem exists_primeLift_of_isPrincipal {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    [IsDomain (A ⧸ Ideal.span {f})]
    (P : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] (hP : P.IsPrincipal) :
    ∃ Pt : Ideal A, Pt.IsPrime ∧ f ∉ Pt ∧
      Pt ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
  by_cases hbot : P = ⊥
  · subst hbot
    exact exists_primeLift_of_eq_bot f hf_ne
  · obtain ⟨g, rfl⟩ := hP.principal
    have hg0 : g ≠ 0 := fun h => hbot (by simp [h])
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective g
    let π := Ideal.Quotient.mk (Ideal.span {f})
    let I : Ideal A := Ideal.span {x}
    have hsup : I ⊔ Ideal.span {f} = (Ideal.span {g}).comap π := by
      ext a
      simp only [Ideal.mem_comap, mem_span_singleton]
      constructor
      · intro ha
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨c, rfl⟩ := mem_span_singleton.mp hu
        have hπv : π v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
        refine ⟨π c, ?_⟩
        calc
          π (x * c + v) = π x * π c + π v := by rw [map_add, map_mul]
          _ = g * π c := by rw [hx, hπv, add_zero]
      · rintro ⟨s, hs⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        have hsub : a - x * b ∈ Ideal.span {f} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hx, hs, sub_self]
        have heq : x * b + (a - x * b) = a := add_sub_cancel _ _
        rw [← heq]
        exact Ideal.add_mem _ (mem_sup_left (mem_span_singleton.mpr ⟨b, rfl⟩))
          (mem_sup_right hsub)
    have hf_reg : ∀ z : A ⧸ I, f • z = 0 → z = 0 := by
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hfa : f * a ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa [Algebra.smul_def] using hz
      obtain ⟨b, hb⟩ := mem_span_singleton.mp hfa
      have hπ : g * π b = 0 := by
        calc
          g * π b = π x * π b := by rw [hx]
          _ = π (x * b) := (map_mul π x b).symm
          _ = π (f * a) := by rw [hb]
          _ = π f * π a := map_mul π f a
          _ = 0 := by
            have : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl)
            rw [this, zero_mul]
      have hπb0 : π b = 0 := (mul_eq_zero.mp hπ).resolve_left hg0
      obtain ⟨c, hc⟩ := mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hπb0)
      have hac : f * a = f * (x * c) := by
        calc
          f * a = x * b := hb
          _ = x * (f * c) := by rw [hc]
          _ = f * (x * c) := by ring
      have ha_eq : a = x * c := mul_left_cancel₀ hf_ne hac
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr ⟨c, ha_eq⟩)
    obtain ⟨hI_prime, hfI⟩ := isPrime_lift_of_regular_mod f hf_max (Ideal.span {g}) I hsup hf_reg
    exact ⟨I, hI_prime, hfI, hsup⟩

/-- Local two-element regular-sequence swap in a Noetherian local ring:
if `f, x ∈ m_B`, `f` is `B`-regular and `x mod f` is `B/(f)`-regular,
then `x` is `B`-regular and `f mod x` is `B/(x)`-regular. -/
theorem regular_swap_local {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (f x : B) (hf_max : f ∈ maximalIdeal B)
    (hf : ∀ z : B, f * z = 0 → z = 0)
    (hx_mod : ∀ z : B, x * z ∈ Ideal.span {f} → z ∈ Ideal.span {f}) :
    (∀ z : B, x * z = 0 → z = 0) ∧ (∀ z : B, f * z ∈ Ideal.span {x} → z ∈ Ideal.span {x}) := by
  have hx_reg : ∀ z : B, x * z = 0 → z = 0 := by
    intro z hz
    have hpow : ∀ k : ℕ, z ∈ Ideal.span ({f} : Set B) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Ideal.span_singleton_pow] at ih ⊢
        obtain ⟨w, hw⟩ := mem_span_singleton.mp ih
        have hfxw : f ^ k * (x * w) = 0 := by
          calc
            f ^ k * (x * w) = x * (f ^ k * w) := by ring
            _ = x * z := by rw [hw]
            _ = 0 := hz
        have hpow_reg : ∀ t : ℕ, ∀ u : B, f ^ t * u = 0 → u = 0 := fun t => by
          induction t with
          | zero => intro u hu; simpa using hu
          | succ t iht =>
            intro u hu
            have hfu : f * (f ^ t * u) = 0 := by
              calc
                f * (f ^ t * u) = f ^ (t + 1) * u := by rw [pow_succ]; ring
                _ = 0 := hu
            exact iht u (hf _ hfu)
        have hxw : x * w = 0 := hpow_reg k (x * w) hfxw
        obtain ⟨w', hw'⟩ := mem_span_singleton.mp (hx_mod w (hxw ▸ Ideal.zero_mem _))
        rw [hw, hw', pow_succ']
        exact mem_span_singleton.mpr ⟨w', by ring⟩
    have hJf_ne : Ideal.span ({f} : Set B) ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal B).ne_top
        (top_unique (h ▸ span_le.mpr (Set.singleton_subset_iff.mpr hf_max)))
    have hkrull : ⨅ k : ℕ, Ideal.span ({f} : Set B) ^ k = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {f}) hJf_ne
    exact Ideal.mem_bot.mp (hkrull ▸ Ideal.mem_iInf.mpr hpow)
  have hf_mod : ∀ z : B, f * z ∈ Ideal.span {x} → z ∈ Ideal.span {x} := by
    intro z hz
    obtain ⟨w, hw⟩ := mem_span_singleton.mp hz
    have hxw_f : x * w ∈ Ideal.span {f} := mem_span_singleton.mpr ⟨z, hw.symm⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (hx_mod w hxw_f)
    have hfzc : f * z = f * (x * c) := by
      calc
        f * z = x * w := hw
        _ = x * (f * c) := by rw [hc]
        _ = f * (x * c) := by ring
    have hz_eq : z = x * c := by
      apply sub_eq_zero.mp
      apply hf (z - x * c)
      rw [mul_sub, hfzc, sub_self]
    exact mem_span_singleton.mpr ⟨c, hz_eq⟩
  exact ⟨hx_reg, hf_mod⟩

/-- Regularity predicate for a list `l` modulo an ideal `I` in a local ring `A`. -/
def IsRegularSeqIn (A : Type) [CommRing A] [IsLocalRing A] : Ideal A → List A → Prop
  | _, [] => True
  | I, x :: xs => x ∈ maximalIdeal A ∧ (∀ z : A, x * z ∈ I → z ∈ I) ∧
      IsRegularSeqIn A (I ⊔ Ideal.span {x}) xs

private lemma regular_swap_seq {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∀ (l : List A) (J : Ideal A) (f : A),
      J ≠ ⊤ → f ∈ maximalIdeal A →
      (∀ z : A, f * z ∈ J → z ∈ J) →
      IsRegularSeqIn A (J ⊔ Ideal.span {f}) l →
      ∀ z : A, f * z ∈ J ⊔ Ideal.ofList l → z ∈ J ⊔ Ideal.ofList l := by
  intro l
  induction l with
  | nil =>
    intro J f _ _ hfJ _ z hz
    simpa [Ideal.ofList_nil] using hfJ z (by simpa [Ideal.ofList_nil] using hz)
  | cons x xs ih =>
    intro J f hJ_ne hf_max hfJ hseq z hz
    rcases hseq with ⟨hx_max, hx_modJ, hxs⟩
    let _ : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
    let _ : IsLocalRing (A ⧸ J) := z36 J
    let fB : A ⧸ J := Ideal.Quotient.mk J f
    let xB : A ⧸ J := Ideal.Quotient.mk J x
    have hfB_max : fB ∈ maximalIdeal (A ⧸ J) := by
      have hm : (maximalIdeal (A ⧸ J)).comap (Ideal.Quotient.mk J) = maximalIdeal A :=
        eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
      change f ∈ (maximalIdeal (A ⧸ J)).comap (Ideal.Quotient.mk J)
      rw [hm]
      exact hf_max
    have hfB_reg : ∀ u : A ⧸ J, fB * u = 0 → u = 0 := fun u hu => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hfJ a hu)
    have hxB_mod : ∀ u : A ⧸ J, xB * u ∈ Ideal.span {fB} → u ∈ Ideal.span {fB} := by
      intro u hu
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨q, hq⟩ := mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsub : x * a - f * b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul]
        exact sub_eq_zero.mpr hq
      have hmem : x * a ∈ J ⊔ Ideal.span {f} := by
        have heq : (x * a - f * b) + f * b = x * a := sub_add_cancel _ _
        rw [← heq]
        exact Ideal.add_mem _ (mem_sup_left hsub)
          (mem_sup_right (mem_span_singleton.mpr ⟨b, rfl⟩))
      obtain ⟨u', hu', v', hv', huv⟩ := Submodule.mem_sup.mp (hx_modJ a hmem)
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv'
      rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu', zero_add]
      exact mem_span_singleton.mpr ⟨Ideal.Quotient.mk J c, map_mul _ f c⟩
    have hfB_mod : ∀ u : A ⧸ J, fB * u ∈ Ideal.span {xB} → u ∈ Ideal.span {xB} :=
      (regular_swap_local fB xB hfB_max hfB_reg hxB_mod).2
    let J' : Ideal A := J ⊔ Ideal.span {x}
    have hJ'_le : J' ≤ maximalIdeal A :=
      sup_le (le_maximalIdeal hJ_ne) (span_le.mpr (Set.singleton_subset_iff.mpr hx_max))
    have hJ'_ne : J' ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal A).ne_top (top_unique (h ▸ hJ'_le))
    have hfJ' : ∀ a : A, f * a ∈ J' → a ∈ J' := by
      intro a ha
      obtain ⟨u', hu', v', hv', huv⟩ := Submodule.mem_sup.mp ha
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv'
      have hmod : fB * Ideal.Quotient.mk J a ∈ Ideal.span {xB} := by
        refine mem_span_singleton.mpr ⟨Ideal.Quotient.mk J c, ?_⟩
        rw [← map_mul, ← map_mul, ← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu', zero_add]
      obtain ⟨q, hq⟩ := mem_span_singleton.mp (hfB_mod _ hmod)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsub : a - x * b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
        exact sub_eq_zero.mpr hq
      have heq : (a - x * b) + x * b = a := sub_add_cancel _ _
      rw [← heq]
      exact Ideal.add_mem _ (mem_sup_left hsub)
        (mem_sup_right (mem_span_singleton.mpr ⟨b, rfl⟩))
    have hxs' : IsRegularSeqIn A (J' ⊔ Ideal.span {f}) xs := by
      have hcomm : (J ⊔ Ideal.span {f}) ⊔ Ideal.span {x} = J' ⊔ Ideal.span {f} := by
        simp only [J', sup_assoc]
        rw [sup_comm (Ideal.span {f}) (Ideal.span {x})]
      rwa [← hcomm]
    have hres := ih J' f hJ'_ne hf_max hfJ' hxs' z
    have hsup_eq : J' ⊔ Ideal.ofList xs = J ⊔ Ideal.ofList (x :: xs) := by
      rw [Ideal.ofList_cons]
      simp only [J', sup_assoc]
    rw [hsup_eq] at hres
    exact hres hz

private lemma ofList_sup_span_eq_comap {A : Type} [CommRing A] (f : A) (l : List A) :
    Ideal.ofList l ⊔ Ideal.span {f} =
      (Ideal.ofList (l.map (Ideal.Quotient.mk (Ideal.span {f})))).comap
        (Ideal.Quotient.mk (Ideal.span {f})) := by
  let π := Ideal.Quotient.mk (Ideal.span {f})
  induction l with
  | nil =>
    simp only [List.map_nil, Ideal.ofList_nil, bot_sup_eq]
    ext x
    simp [Ideal.Quotient.eq_zero_iff_mem]
  | cons x xs ih =>
    rw [List.map_cons, Ideal.ofList_cons, Ideal.ofList_cons]
    ext a
    simp only [Ideal.mem_comap]
    constructor
    · intro ha
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hu₁
      have hπv : π v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
      have hu₂' : π u₂ ∈ Ideal.ofList (xs.map π) := by
        rw [← Ideal.mem_comap, ← ih]
        exact mem_sup_left hu₂
      rw [map_add, map_add, hπv, add_zero, map_mul]
      exact Ideal.add_mem _ (mem_sup_left (mem_span_singleton.mpr ⟨π c, rfl⟩))
        (mem_sup_right hu₂')
    · intro ha
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp ha
      obtain ⟨q, hq⟩ := mem_span_singleton.mp hs
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective t
      have ha₂' : a₂ ∈ Ideal.ofList xs ⊔ Ideal.span {f} := by
        rw [ih, Ideal.mem_comap, ha₂]
        exact ht
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ha₂'
      have hdiff : a - (x * b + u + v) ∈ Ideal.span {f} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        calc
          π (a - (x * b + u + v))
              = π a - (π (x * b) + π u + π v) := by simp only [map_sub, map_add]
          _ = π a - (s + π u + 0) := by
              rw [map_mul, ← hq, Ideal.Quotient.eq_zero_iff_mem.mpr hv]
          _ = π a - (s + (π u + π v)) := by
              rw [add_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero]
          _ = π a - (s + t) := by rw [← map_add, huv, ha₂]
          _ = 0 := by rw [hst, sub_self]
      have heq : x * b + u + (v + (a - (x * b + u + v))) = a := by ring
      rw [← heq]
      exact Ideal.add_mem _
        (mem_sup_left (Ideal.add_mem _ (mem_sup_left (mem_span_singleton.mpr ⟨b, rfl⟩))
          (mem_sup_right hu)))
        (mem_sup_right (Ideal.add_mem _ hv hdiff))

/-- Complete-intersection prime ideals of `S = A ⧸ (f)` (generated by an `S`-regular sequence,
lifted to `IsRegularSeqIn A (Ideal.span {f}) l`) always admit a cyclic prime lift `Ideal.ofList l`. -/
theorem exists_primeLift_of_regular_seq {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (f : A) (hf_max : f ∈ maximalIdeal A)
    (hf_regA : ∀ z : A, f * z = 0 → z = 0)
    (P : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime]
    (l : List A) (hl_reg : IsRegularSeqIn A (Ideal.span {f}) l)
    (hl_gen : Ideal.ofList (l.map (Ideal.Quotient.mk (Ideal.span {f}))) = P) :
    ∃ Pt : Ideal A, Pt.IsPrime ∧ f ∉ Pt ∧
      Pt ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
  let I := Ideal.ofList l
  have hsup : I ⊔ Ideal.span {f} = P.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
    rw [← hl_gen]
    exact ofList_sup_span_eq_comap f l
  have hreg_list : ∀ z : A, f * z ∈ I → z ∈ I := by
    have h0 := regular_swap_seq l ⊥ f bot_ne_top hf_max
      (fun z hz => by
        rw [Ideal.mem_bot] at hz ⊢
        exact hf_regA z hz)
      (by simpa [bot_sup_eq] using hl_reg)
    simpa [bot_sup_eq] using h0
  have hf_regI : ∀ z : A ⧸ I, f • z = 0 → z = 0 := fun z hz => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hfa : f * a ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Algebra.smul_def] using hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg_list a hfa)
  obtain ⟨hI_prime, hfI⟩ := isPrime_lift_of_regular_mod f hf_max P I hsup hf_regI
  exact ⟨I, hI_prime, hfI, hsup⟩

/-- Vanishing for principal primes (including `P = ⊥` and height-1 primes) on `S = A ⧸ (f)`. -/
theorem vanishing_of_isPrincipal_unramified_quotient
    (A : Type) [CommRing A] [IsRegularLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hnonram : (ringChar (ResidueField A) : A) = 0 ∨
      (ringChar (ResidueField A) : A) ∉ maximalIdeal A ^ 2)
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (_hregS : IsRegularLocalRing (A ⧸ Ideal.span {f}))
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (hprinc : P.IsPrincipal ∨ Q.IsPrincipal)
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q)))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    Module.intersectionMultiplicity (A ⧸ Ideal.span {f})
      ((A ⧸ Ideal.span {f}) ⧸ P) ((A ⧸ Ideal.span {f}) ⧸ Q) = 0 := by
  let _ : IsDomain A := isDomain_of_isRegularLocalRing A
  have _ : IsDomain (A ⧸ Ideal.span {f}) := @isDomain_of_isRegularLocalRing _ _ _hregS
  rcases hprinc with hP | hQ
  · obtain ⟨Pt, hPt, hfP, hsup⟩ := exists_primeLift_of_isPrincipal f hf_max hf_ne P hP
    exact vanishing_of_unramified_primeLift A hnonram f hf_max hf_ne _hregS P Q Pt hfP hsup hfin hlt
  · obtain ⟨Qt, hQt, hfQ, hsup⟩ := exists_primeLift_of_isPrincipal f hf_max hf_ne Q hQ
    exact vanishing_of_unramified_primeLift_right A hnonram f hf_max hf_ne _hregS P Q Qt hfQ hsup hfin hlt

/-- Vanishing for arbitrary-height complete-intersection primes on `S = A ⧸ (f)`. -/
theorem vanishing_of_completeIntersection_unramified_quotient
    (A : Type) [CommRing A] [IsRegularLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hnonram : (ringChar (ResidueField A) : A) = 0 ∨
      (ringChar (ResidueField A) : A) ∉ maximalIdeal A ^ 2)
    (f : A) (hf_max : f ∈ maximalIdeal A) (hf_ne : f ≠ 0)
    (_hregS : IsRegularLocalRing (A ⧸ Ideal.span {f}))
    (P Q : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] [Q.IsPrime]
    (hCI : (∃ l : List A, IsRegularSeqIn A (Ideal.span {f}) l ∧
        Ideal.ofList (l.map (Ideal.Quotient.mk (Ideal.span {f}))) = P) ∨
      (∃ l : List A, IsRegularSeqIn A (Ideal.span {f}) l ∧
        Ideal.ofList (l.map (Ideal.Quotient.mk (Ideal.span {f}))) = Q))
    (hfin : IsFiniteLength (A ⧸ Ideal.span {f})
      (((A ⧸ Ideal.span {f}) ⧸ P) ⊗[(A ⧸ Ideal.span {f})] ((A ⧸ Ideal.span {f}) ⧸ Q)))
    (hlt : ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ P) +
      ringKrullDim ((A ⧸ Ideal.span {f}) ⧸ Q) < ringKrullDim (A ⧸ Ideal.span {f})) :
    Module.intersectionMultiplicity (A ⧸ Ideal.span {f})
      ((A ⧸ Ideal.span {f}) ⧸ P) ((A ⧸ Ideal.span {f}) ⧸ Q) = 0 := by
  let _ : IsDomain A := isDomain_of_isRegularLocalRing A
  have hf_regA : ∀ z : A, f * z = 0 → z = 0 := fun z hz =>
    (mul_eq_zero.mp hz).resolve_left hf_ne
  rcases hCI with ⟨l, hl_reg, hl_gen⟩ | ⟨l, hl_reg, hl_gen⟩
  · obtain ⟨Pt, hPt, hfP, hsup⟩ := exists_primeLift_of_regular_seq f hf_max hf_regA P l hl_reg hl_gen
    exact vanishing_of_unramified_primeLift A hnonram f hf_max hf_ne _hregS P Q Pt hfP hsup hfin hlt
  · obtain ⟨Qt, hQt, hfQ, hsup⟩ := exists_primeLift_of_regular_seq f hf_max hf_regA Q l hl_reg hl_gen
    exact vanishing_of_unramified_primeLift_right A hnonram f hf_max hf_ne _hregS P Q Qt hfQ hsup hfin hlt

#print axioms unramified_primeLift_isFiniteLength
#print axioms unramified_primeLift_dim_lt
#print axioms vanishing_of_unramified_primeLift
#print axioms vanishing_of_unramified_primeLift_right
#print axioms isPrime_lift_of_regular_mod
#print axioms exists_primeLift_of_eq_bot
#print axioms exists_primeLift_of_isPrincipal
#print axioms regular_swap_local
#print axioms exists_primeLift_of_regular_seq
#print axioms vanishing_of_isPrincipal_unramified_quotient
#print axioms vanishing_of_completeIntersection_unramified_quotient

end SerreHandoff
