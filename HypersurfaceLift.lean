import AuslanderBuchsbaum
import HypersurfaceVanishingBase

open TensorProduct IsLocalRing

namespace SerreHandoff

/-- A finite lift regular for the hypersurface equation gives a bounded free resolution
after reduction. No flatness assumption on the quotient ring is used. -/
theorem hypersurfaceLift_resolution (Q : Type) [CommRing Q] [IsRegularLocalRing Q]
    (f : Q) (hf : f ∈ nonZeroDivisors Q)
    (L : Type) [AddCommGroup L] [Module Q L] [Module.Finite Q L]
    (hL : ∀ z : L, f • z = 0 → z = 0) :
    FiniteFreeRes (Q ⧸ Ideal.span {f}) (maximalIdeal Q).spanFinrank
      ((Q ⧸ Ideal.span {f}) ⊗[Q] L) :=
  finiteFreeRes_baseChange_quot hf _ L hL (finiteFreeRes_of_isRegularLocalRing Q L)

/-- Degree-zero length comparison in the order N, L for an actual base change. -/
theorem hypersurfaceLift_tensor_length (Q : Type) [CommRing Q] (f : Q)
    (L N : Type) [AddCommGroup L] [Module Q L] [AddCommGroup N]
    [Module Q N] [Module (Q ⧸ Ideal.span {f}) N] [IsScalarTower Q (Q ⧸ Ideal.span {f}) N] :
    Module.length (Q ⧸ Ideal.span {f})
      (N ⊗[(Q ⧸ Ideal.span {f})] ((Q ⧸ Ideal.span {f}) ⊗[Q] L)) =
    Module.length Q (N ⊗[Q] L) := by
  let R := Q ⧸ Ideal.span {f}
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange Q R R N L
  exact e.length_eq.trans (Module.length_eq_of_surjective
    (S := Q) (R := R) (M := N ⊗[Q] L) Ideal.Quotient.mk_surjective).symm

open SerreH4Proof

/-- First Tor of a cokernel of an injection into a projective module,
measured by the kernel after tensoring. -/
theorem tor_one_length_presentation {A : Type} [CommRing A]
    (N K F L : Type) [AddCommGroup N] [Module A N] [AddCommGroup K] [Module A K]
    [AddCommGroup F] [Module A F] [Module.Projective A F] [AddCommGroup L] [Module A L]
    (i : K →ₗ[A] F) (p : F →ₗ[A] L) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : LinearMap.range i = LinearMap.ker p) :
    Module.length A (torMod A N L 1) = Module.length A (LinearMap.ker (i.lTensor N)) := by
  obtain ⟨δ, hd, _, he⟩ := horseshoe_tor_les (R := A) N i p hi hp hex
  have hsub := tor_succ_subsingleton_of_projective (R := A) N F 0
  have hinj : Function.Injective (δ 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨z, hz⟩ := (he 0 a).mp ha
    simpa [Subsingleton.elim z 0] using hz.symm
  exact (LinearEquiv.ofInjective (δ 0) hinj).length_eq.trans
    (length_ker_lTensor_eq_range_delta (R := A) N i (δ 0) (hd 0)).symm

/-- Positive-degree dimension shift for a projective middle term. -/
theorem tor_shift_length_presentation {A : Type} [CommRing A]
    (N K F L : Type) [AddCommGroup N] [Module A N] [AddCommGroup K] [Module A K]
    [AddCommGroup F] [Module A F] [Module.Projective A F] [AddCommGroup L] [Module A L]
    (i : K →ₗ[A] F) (p : F →ₗ[A] L) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : LinearMap.range i = LinearMap.ker p) (j : ℕ) :
    Module.length A (torMod A N L (j + 2)) = Module.length A (torMod A N K (j + 1)) := by
  obtain ⟨δ, hd, _, he⟩ := horseshoe_tor_les (R := A) N i p hi hp hex
  have := tor_succ_subsingleton_of_projective (R := A) N F j
  have := tor_succ_subsingleton_of_projective (R := A) N F (j + 1)
  apply (LinearEquiv.ofBijective (δ (j + 1)) ?_).length_eq
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨z, hz⟩ := (he (j + 1) a).mp ha
    simpa [Subsingleton.elim z 0] using hz.symm
  · intro a
    exact (hd (j + 1) a).mp (Subsingleton.elim _ _)

/-- Invariance of `Tor` length under linear isomorphism in the second variable. -/
theorem torMod_length_congr_right {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (i : ℕ) :
    Module.length R (torMod R M A i) = Module.length R (torMod R M B i) :=
  (((CategoryTheory.Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).mapIso
    e.toModuleIso).toLinearEquiv.length_eq

/-- Invariance of `Tor` length under linear isomorphism in the first variable. -/
theorem torMod_length_congr_left {R : Type} [CommRing R]
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (N : Type) [AddCommGroup N] [Module R N] (i : ℕ) :
    Module.length R (torMod R M₁ N i) = Module.length R (torMod R M₂ N i) :=
  (((CategoryTheory.Tor (ModuleCat.{0} R) i).mapIso e.toModuleIso).app
    (ModuleCat.of R N)).toLinearEquiv.length_eq

/-- Invariance of `Module.intersectionMultiplicity` under linear isomorphism in the second variable. -/
theorem intersectionMultiplicity_congr_right {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) :
    Module.intersectionMultiplicity R M A = Module.intersectionMultiplicity R M B := by
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  rw [torMod_length_congr_right M e i]

/-- Invariance of `Module.intersectionMultiplicity` under linear isomorphism in the first variable. -/
theorem intersectionMultiplicity_congr_left {R : Type} [CommRing R]
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (N : Type) [AddCommGroup N] [Module R N] :
    Module.intersectionMultiplicity R M₁ N = Module.intersectionMultiplicity R M₂ N := by
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  rw [torMod_length_congr_left e N i]

private lemma surj_finsupp_linearCombination (Q L : Type) [CommRing Q]
    [AddCommGroup L] [Module Q L] :
    Function.Surjective (Finsupp.linearCombination Q (id : L → L)) := fun l =>
  ⟨Finsupp.single l 1, by simp [Finsupp.linearCombination_single]⟩

private lemma baseChangeKer_range {Q : Type} [CommRing Q] {f : Q} {L : Type}
    [AddCommGroup L] [Module Q L] (hL : ∀ z : L, f • z = 0 → z = 0)
    {F : Type} [AddCommGroup F] [Module Q F] [Module.Free Q F]
    (p : F →ₗ[Q] L) (hp : Function.Surjective p) :
    let R := Q ⧸ Ideal.span {f}
    let pR := LinearMap.baseChange R p
    let eK := baseChangeKerEquiv f hL p hp (one_tmul_eq_zero_of_free f)
    LinearMap.range ((LinearMap.ker pR).subtype.comp eK.toLinearMap) = LinearMap.ker pR := by
  intro R pR eK
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (eK y).2
  · intro hx
    refine ⟨eK.symm ⟨x, hx⟩, ?_⟩
    simp

private lemma hypersurfaceLift_tor_one_length_aux (Q : Type) [CommRing Q] (f : Q)
    (L N F : Type) [AddCommGroup L] [Module Q L] (hL : ∀ z : L, f • z = 0 → z = 0)
    [AddCommGroup N] [Module Q N] [Module (Q ⧸ Ideal.span {f}) N]
    [IsScalarTower Q (Q ⧸ Ideal.span {f}) N]
    [AddCommGroup F] [Module Q F] [Module.Free Q F]
    (p : F →ₗ[Q] L) (hp : Function.Surjective p) :
    Module.length (Q ⧸ Ideal.span {f})
      (torMod (Q ⧸ Ideal.span {f}) N ((Q ⧸ Ideal.span {f}) ⊗[Q] L) 1) =
    Module.length Q (torMod Q N L 1) := by
  let R := Q ⧸ Ideal.span {f}
  let K : Type := LinearMap.ker p
  let ι : K →ₗ[Q] F := (LinearMap.ker p).subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have hexQ : LinearMap.range ι = LinearMap.ker p := Submodule.range_subtype (LinearMap.ker p)
  have hQ1 : Module.length Q (torMod Q N L 1) =
      Module.length Q (LinearMap.ker (ι.lTensor N)) :=
    tor_one_length_presentation (A := Q) N K F L ι p hι hp hexQ
  have _ : Module.Free R (R ⊗[Q] F) :=
    Module.Free.of_basis ((Module.Free.chooseBasis Q F).baseChange R)
  let pR : (R ⊗[Q] F) →ₗ[R] (R ⊗[Q] L) := LinearMap.baseChange R p
  have hpR : Function.Surjective pR := LinearMap.lTensor_surjective R hp
  let eK : (R ⊗[Q] K) ≃ₗ[R] LinearMap.ker pR :=
    baseChangeKerEquiv f hL p hp (one_tmul_eq_zero_of_free f)
  let ιR : (R ⊗[Q] K) →ₗ[R] (R ⊗[Q] F) := (LinearMap.ker pR).subtype.comp eK.toLinearMap
  have hιR : Function.Injective ιR := Subtype.val_injective.comp eK.injective
  have hexR : LinearMap.range ιR = LinearMap.ker pR := baseChangeKer_range hL p hp
  have hR1 : Module.length R (torMod R N (R ⊗[Q] L) 1) =
      Module.length R (LinearMap.ker (ιR.lTensor N)) :=
    tor_one_length_presentation (A := R) N (R ⊗[Q] K) (R ⊗[Q] F) (R ⊗[Q] L)
      ιR pR hιR hpR hexR
  let cK : (N ⊗[R] (R ⊗[Q] K)) ≃ₗ[R] (N ⊗[Q] K) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange Q R R N K
  let cF : (N ⊗[R] (R ⊗[Q] F)) ≃ₗ[R] (N ⊗[Q] F) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange Q R R N F
  let ιNR : (N ⊗[Q] K) →ₗ[R] (N ⊗[Q] F) := TensorProduct.AlgebraTensorModule.lTensor R N ι
  have hcomm : ∀ t : N ⊗[R] (R ⊗[Q] K), cF ((ιR.lTensor N) t) = ιNR (cK t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul n u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r k =>
        have hιR_tmul : ιR (r ⊗ₜ[Q] k) = r ⊗ₜ[Q] k.1 :=
          coe_baseChangeKerEquiv_tmul f hL p hp (one_tmul_eq_zero_of_free f) r k
        simp only [LinearMap.lTensor_tmul, hιR_tmul, cF, cK,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          ιNR, TensorProduct.AlgebraTensorModule.lTensor_tmul]
        rfl
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [TensorProduct.tmul_add, map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
  let cKerR : LinearMap.ker (ιR.lTensor N) ≃ₗ[R] LinearMap.ker ιNR :=
    { toFun := fun x => ⟨cK x.1, by
        rw [LinearMap.mem_ker, ← hcomm, LinearMap.mem_ker.mp x.2, map_zero]⟩
      invFun := fun y => ⟨cK.symm y.1, by
        rw [LinearMap.mem_ker]
        apply cF.injective
        rw [hcomm, cK.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (cK.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (cK.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ => Subtype.ext (map_add cK x₁.1 x₂.1)
      map_smul' := fun r x => Subtype.ext (map_smul cK r x.1) }
  let cKerQ : LinearMap.ker ιNR ≃ₗ[Q] LinearMap.ker (ι.lTensor N) :=
    { toFun := fun y => ⟨y.1, by
        rw [LinearMap.mem_ker]
        exact (congrArg (fun g : (N ⊗[Q] K → N ⊗[Q] F) => g y.1)
          (TensorProduct.AlgebraTensorModule.coe_lTensor (A := R) (M := N) ι)).symm.trans
          (LinearMap.mem_ker.mp y.2)⟩
      invFun := fun y => ⟨y.1, by
        rw [LinearMap.mem_ker]
        exact (congrArg (fun g : (N ⊗[Q] K → N ⊗[Q] F) => g y.1)
          (TensorProduct.AlgebraTensorModule.coe_lTensor (A := R) (M := N) ι)).trans
          (LinearMap.mem_ker.mp y.2)⟩
      left_inv := fun y => by ext; rfl
      right_inv := fun y => by ext; rfl
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; simp }
  rw [hR1, hQ1]
  exact cKerR.length_eq.trans ((Module.length_eq_of_surjective
    (S := Q) (R := R) (M := LinearMap.ker ιNR) Ideal.Quotient.mk_surjective).symm.trans
    cKerQ.length_eq)

/-- Degree-one `Tor` length comparison across a hypersurface quotient `R = Q ⧸ (f)`
when `f` is regular on `Q` and `L`. -/
theorem hypersurfaceLift_tor_one_length (Q : Type) [CommRing Q] (f : Q)
    (L N : Type) [AddCommGroup L] [Module Q L] (hL : ∀ z : L, f • z = 0 → z = 0)
    [AddCommGroup N] [Module Q N] [Module (Q ⧸ Ideal.span {f}) N]
    [IsScalarTower Q (Q ⧸ Ideal.span {f}) N] :
    Module.length (Q ⧸ Ideal.span {f})
      (torMod (Q ⧸ Ideal.span {f}) N ((Q ⧸ Ideal.span {f}) ⊗[Q] L) 1) =
    Module.length Q (torMod Q N L 1) :=
  hypersurfaceLift_tor_one_length_aux Q f L N (L →₀ Q) hL
    (Finsupp.linearCombination Q id) (surj_finsupp_linearCombination Q L)

/-- All-degree `Tor` length comparison across a hypersurface quotient `R = Q ⧸ (f)`
when `f` is regular on `Q` and `L`. -/
theorem hypersurfaceLift_tor_length (Q : Type) [CommRing Q] (f : Q)
    (hf : f ∈ nonZeroDivisors Q) (N : Type) [AddCommGroup N]
    [Module Q N] [Module (Q ⧸ Ideal.span {f}) N] [IsScalarTower Q (Q ⧸ Ideal.span {f}) N] :
    ∀ (i : ℕ) (L : Type) [AddCommGroup L] [Module Q L],
      (∀ z : L, f • z = 0 → z = 0) →
      Module.length (Q ⧸ Ideal.span {f})
        (torMod (Q ⧸ Ideal.span {f}) N ((Q ⧸ Ideal.span {f}) ⊗[Q] L) i) =
      Module.length Q (torMod Q N L i) := by
  let R := Q ⧸ Ideal.span {f}
  intro i
  induction i with
  | zero =>
    intro L _ _ hL
    rw [(torZeroEquiv R N (R ⊗[Q] L)).length_eq, (torZeroEquiv Q N L).length_eq]
    exact hypersurfaceLift_tensor_length Q f L N
  | succ k ih =>
    cases k with
    | zero =>
      intro L _ _ hL
      exact hypersurfaceLift_tor_one_length Q f L N hL
    | succ j =>
      intro L _ _ hL
      let F : Type := L →₀ Q
      let p : F →ₗ[Q] L := Finsupp.linearCombination Q id
      have hp : Function.Surjective p := surj_finsupp_linearCombination Q L
      let K : Type := LinearMap.ker p
      let ι : K →ₗ[Q] F := (LinearMap.ker p).subtype
      have hι : Function.Injective ι := Subtype.val_injective
      have hexQ : LinearMap.range ι = LinearMap.ker p := Submodule.range_subtype (LinearMap.ker p)
      have hregF : ∀ v : F, f • v = 0 → v = 0 := smul_regular_of_free_of_nonZeroDivisor hf
      have hregK : ∀ z : K, f • z = 0 → z = 0 := fun z hz =>
        Subtype.ext (hregF z.1 (congrArg Subtype.val hz))
      let bF := Module.Free.chooseBasis Q F
      have _ : Module.Free R (R ⊗[Q] F) := Module.Free.of_basis (bF.baseChange R)
      let pR : (R ⊗[Q] F) →ₗ[R] (R ⊗[Q] L) := LinearMap.baseChange R p
      have hpR : Function.Surjective pR := LinearMap.lTensor_surjective R hp
      let eK : (R ⊗[Q] K) ≃ₗ[R] LinearMap.ker pR :=
        baseChangeKerEquiv f hL p hp (one_tmul_eq_zero_of_free f)
      let ιR : (R ⊗[Q] K) →ₗ[R] (R ⊗[Q] F) := (LinearMap.ker pR).subtype.comp eK.toLinearMap
      have hιR : Function.Injective ιR := Subtype.val_injective.comp eK.injective
      have hexR : LinearMap.range ιR = LinearMap.ker pR := baseChangeKer_range hL p hp
      rw [tor_shift_length_presentation (A := R) N (R ⊗[Q] K) (R ⊗[Q] F) (R ⊗[Q] L)
        ιR pR hιR hpR hexR j]
      rw [tor_shift_length_presentation (A := Q) N K F L ι p hι hp hexQ j]
      exact ih K hregK

/-- Alternating-sum intersection multiplicity equality across `R = Q ⧸ (f)`. -/
theorem hypersurfaceLift_intersectionMultiplicity_eq (Q : Type) [CommRing Q] (f : Q)
    (hf : f ∈ nonZeroDivisors Q)
    (L N : Type) [AddCommGroup L] [Module Q L] (hL : ∀ z : L, f • z = 0 → z = 0)
    [AddCommGroup N] [Module Q N] [Module (Q ⧸ Ideal.span {f}) N]
    [IsScalarTower Q (Q ⧸ Ideal.span {f}) N] :
    Module.intersectionMultiplicity (Q ⧸ Ideal.span {f}) N ((Q ⧸ Ideal.span {f}) ⊗[Q] L) =
    Module.intersectionMultiplicity Q N L := by
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  rw [hypersurfaceLift_tor_length Q f hf N i L hL]

/-- Form for any `R`-module `M ≃ₗ[R] R ⊗[Q] L`. -/
theorem hypersurfaceLift_intersectionMultiplicity_eq_of_equiv (Q : Type) [CommRing Q] (f : Q)
    (hf : f ∈ nonZeroDivisors Q)
    (L M N : Type) [AddCommGroup L] [Module Q L] (hL : ∀ z : L, f • z = 0 → z = 0)
    [AddCommGroup M] [Module (Q ⧸ Ideal.span {f}) M]
    (e : M ≃ₗ[(Q ⧸ Ideal.span {f})] ((Q ⧸ Ideal.span {f}) ⊗[Q] L))
    [AddCommGroup N] [Module Q N] [Module (Q ⧸ Ideal.span {f}) N]
    [IsScalarTower Q (Q ⧸ Ideal.span {f}) N] :
    Module.intersectionMultiplicity (Q ⧸ Ideal.span {f}) N M =
    Module.intersectionMultiplicity Q N L :=
  (intersectionMultiplicity_congr_right N e).trans
    (hypersurfaceLift_intersectionMultiplicity_eq Q f hf L N hL)

/-- Finite-length equivalence for the lift side. -/
theorem hypersurfaceLift_isFiniteLength_iff (Q : Type) [CommRing Q] (f : Q)
    (L N : Type) [AddCommGroup L] [Module Q L] [AddCommGroup N]
    [Module Q N] [Module (Q ⧸ Ideal.span {f}) N] [IsScalarTower Q (Q ⧸ Ideal.span {f}) N] :
    IsFiniteLength (Q ⧸ Ideal.span {f})
      (N ⊗[(Q ⧸ Ideal.span {f})] ((Q ⧸ Ideal.span {f}) ⊗[Q] L)) ↔
    IsFiniteLength Q (N ⊗[Q] L) := by
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff,
    hypersurfaceLift_tensor_length Q f L N]

#print axioms hypersurfaceLift_resolution
#print axioms hypersurfaceLift_tensor_length
#print axioms tor_one_length_presentation
#print axioms tor_shift_length_presentation
#print axioms torMod_length_congr_right
#print axioms torMod_length_congr_left
#print axioms intersectionMultiplicity_congr_right
#print axioms intersectionMultiplicity_congr_left
#print axioms hypersurfaceLift_tor_one_length
#print axioms hypersurfaceLift_tor_length
#print axioms hypersurfaceLift_intersectionMultiplicity_eq
#print axioms hypersurfaceLift_intersectionMultiplicity_eq_of_equiv
#print axioms hypersurfaceLift_isFiniteLength_iff

end SerreHandoff
