import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible

open TensorProduct

/-!
Gemini Round 3 independent verification file:
constructing `Module.Invertible A M` and `Module.Invertible A I` from local rank-1 freeness
(or local UFD / local principality) at maximal ideals of `A`.
-/

-- 1. Core general theorem: any finitely presented module whose localizations at maximal ideals
--    are isomorphic to `Localization.AtPrime m` is `Module.Invertible`.
theorem invertible_of_isLocalized_maximal
    {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M]
    (Mₚ : ∀ (m : Ideal A) [m.IsMaximal], Type*)
    [∀ (m : Ideal A) [m.IsMaximal], AddCommGroup (Mₚ m)]
    [∀ (m : Ideal A) [m.IsMaximal], Module A (Mₚ m)]
    [∀ (m : Ideal A) [m.IsMaximal], Module (Localization.AtPrime m) (Mₚ m)]
    [∀ (m : Ideal A) [m.IsMaximal], IsScalarTower A (Localization.AtPrime m) (Mₚ m)]
    (f : ∀ (m : Ideal A) [m.IsMaximal], M →ₗ[A] Mₚ m)
    [∀ (m : Ideal A) [m.IsMaximal], IsLocalizedModule.AtPrime m (f m)]
    (H : ∀ (m : Ideal A) [m.IsMaximal],
      Nonempty (Mₚ m ≃ₗ[Localization.AtPrime m] Localization.AtPrime m)) :
    Module.Invertible A M := by
  classical
  constructor
  let dₘ (m : Ideal A) [m.IsMaximal] :
      Module.Dual A M →ₗ[A] Module.Dual (Localization.AtPrime m) (Mₚ m) :=
    IsLocalizedModule.mapExtendScalars m.primeCompl (f m)
      (Algebra.linearMap A (Localization.AtPrime m)) (Localization.AtPrime m)
  let eₘ (m : Ideal A) [m.IsMaximal] :
      Module.Dual (Localization.AtPrime m) (Mₚ m) ⊗[A] Mₚ m ≃ₗ[Localization.AtPrime m]
        Module.Dual (Localization.AtPrime m) (Mₚ m) ⊗[Localization.AtPrime m] Mₚ m :=
    (IsLocalization.moduleTensorEquiv m.primeCompl (Localization.AtPrime m)
      (Module.Dual (Localization.AtPrime m) (Mₚ m)) (Mₚ m)).symm
  let τₘ (m : Ideal A) [m.IsMaximal] :
      Module.Dual A M ⊗[A] M →ₗ[A]
        Module.Dual (Localization.AtPrime m) (Mₚ m) ⊗[Localization.AtPrime m] Mₚ m :=
    ((eₘ m).restrictScalars A).toLinearMap ∘ₗ TensorProduct.map (dₘ m) (f m)
  have hτ : ∀ (m : Ideal A) [m.IsMaximal], IsLocalizedModule.AtPrime m (τₘ m) := by
    intro m _
    exact IsLocalizedModule.of_linearEquiv m.primeCompl
      (TensorProduct.map (dₘ m) (f m)) ((eₘ m).restrictScalars A)
  refine bijective_of_isLocalized_maximal
    (fun m _ => Module.Dual (Localization.AtPrime m) (Mₚ m) ⊗[Localization.AtPrime m] Mₚ m)
    (fun m _ => τₘ m)
    (fun m _ => Localization.AtPrime m)
    (fun m _ => Algebra.linearMap A (Localization.AtPrime m))
    (contractLeft A M)
    (fun m _ => ?_)
  have hmap :
      IsLocalizedModule.map m.primeCompl (τₘ m)
          (Algebra.linearMap A (Localization.AtPrime m)) (contractLeft A M) =
        (contractLeft (Localization.AtPrime m) (Mₚ m)).restrictScalars A := by
    apply IsLocalizedModule.linearMap_ext m.primeCompl (τₘ m)
      (Algebra.linearMap A (Localization.AtPrime m))
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    | tmul φ x =>
      have h1 : (IsLocalizedModule.map m.primeCompl (τₘ m)
          (Algebra.linearMap A (Localization.AtPrime m)) (contractLeft A M))
          (τₘ m (φ ⊗ₜ[A] x)) =
          Algebra.linearMap A (Localization.AtPrime m) (contractLeft A M (φ ⊗ₜ[A] x)) :=
        IsLocalizedModule.map_apply m.primeCompl (τₘ m)
          (Algebra.linearMap A (Localization.AtPrime m)) (contractLeft A M) (φ ⊗ₜ[A] x)
      have h2 : τₘ m (φ ⊗ₜ[A] x) = dₘ m φ ⊗ₜ[Localization.AtPrime m] f m x := rfl
      change ((IsLocalizedModule.map m.primeCompl (τₘ m)
          (Algebra.linearMap A (Localization.AtPrime m)) (contractLeft A M)) (τₘ m (φ ⊗ₜ[A] x))) =
        (contractLeft (Localization.AtPrime m) (Mₚ m)) (τₘ m (φ ⊗ₜ[A] x))
      rw [h1, h2, contractLeft_apply, contractLeft_apply]
      change Algebra.linearMap A (Localization.AtPrime m) (φ x) = (dₘ m φ) (f m x)
      rw [← IsLocalizedModule.map_apply m.primeCompl (f m)
        (Algebra.linearMap A (Localization.AtPrime m)) φ x]
      rfl
  rw [hmap]
  obtain ⟨e⟩ := H m
  have : Module.Invertible (Localization.AtPrime m) (Mₚ m) :=
    Module.Invertible.left
      (TensorProduct.congr e (LinearEquiv.refl (Localization.AtPrime m) (Localization.AtPrime m)) ≪≫ₗ
        TensorProduct.lid (Localization.AtPrime m) (Localization.AtPrime m))
  exact Module.Invertible.bijective

-- 2. Direct answer to Codex's interface (`LocalizedModule` + `Module.Free` + `Module.finrank = 1`).
theorem invertible_of_localization_maximal
    {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M]
    (H : ∀ (m : Ideal A) [m.IsMaximal],
      Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl M) ∧
      Module.finrank (Localization.AtPrime m) (LocalizedModule m.primeCompl M) = 1) :
    Module.Invertible A M := by
  refine invertible_of_isLocalized_maximal
    (fun m _ => LocalizedModule m.primeCompl M)
    (fun m _ => LocalizedModule.mkLinearMap m.primeCompl M)
    (fun m _ => ?_)
  have : Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := (H m).1
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (H m).2
  exact ⟨e.symm⟩

-- 3. Helper: a nonzero principal ideal in a domain is isomorphic to the ring as a module.
theorem linearEquiv_of_isPrincipal_ne_bot
    {R : Type*} [CommRing R] [IsDomain R] (J : Ideal R) (hJ : J.IsPrincipal) (hne : J ≠ ⊥) :
    Nonempty (J ≃ₗ[R] R) := by
  obtain ⟨g, hg⟩ := hJ
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hne
    simpa using hg
  let f : R →ₗ[R] J := {
    toFun := fun r => ⟨r * g, hg ▸ Ideal.mem_span_singleton.mpr ⟨r, by ring⟩⟩
    map_add' := fun r₁ r₂ => by ext; simp [add_mul]
    map_smul' := fun r₁ r₂ => by ext; simp [smul_eq_mul, mul_assoc]
  }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun r₁ r₂ h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hval : r₁ * g = r₂ * g := congrArg Subtype.val h
      exact mul_right_cancel₀ hg0 hval
    · rw [hg, Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨r, by ext; simp [f, mul_comm]⟩
  exact ⟨(LinearEquiv.ofBijective f hf_bij).symm⟩

-- 4. Invertibility of a nonzero ideal over a Noetherian domain from local principality at maximal ideals.
theorem invertible_ideal_of_localization_maximal_isPrincipal
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (I : Ideal A) (hI : I ≠ ⊥)
    (H : ∀ (m : Ideal A) [m.IsMaximal],
      (I.map (algebraMap A (Localization.AtPrime m))).IsPrincipal) :
    Module.Invertible A I := by
  have : Module.FinitePresentation A I := Module.finitePresentation_of_finite A I
  refine invertible_of_isLocalized_maximal
    (fun m _ => I.map (algebraMap A (Localization.AtPrime m)))
    (fun m _ => Algebra.idealMap (Localization.AtPrime m) I)
    (fun m _ => ?_)
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (Ideal.primeCompl_le_nonZeroDivisors m)
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime m)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors m)
  have hne : I.map (algebraMap A (Localization.AtPrime m)) ≠ ⊥ := by
    simpa [Ideal.map_eq_bot_iff_of_injective hinj] using hI
  exact linearEquiv_of_isPrincipal_ne_bot _ (H m) hne

-- 5. Invertibility of a height-1 prime ideal when localizations at maximal ideals are UFDs.
theorem invertible_ideal_of_height_eq_one_of_localization_maximal_ufd
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime] (hht : I.height = 1)
    (hufd : ∀ (m : Ideal A) [m.IsMaximal],
      UniqueFactorizationMonoid (Localization.AtPrime m)) :
    Module.Invertible A I := by
  have hI : I ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hht
  refine invertible_ideal_of_localization_maximal_isPrincipal I hI (fun m _ => ?_)
  by_cases hle : I ≤ m
  · have hdisj : Disjoint (m.primeCompl : Set A) (I : Set A) :=
      Set.disjoint_left.mpr fun a ha haI => ha (hle haI)
    have : (I.map (algebraMap A (Localization.AtPrime m))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ I ‹I.IsPrime› hdisj
    have : IsDomain (Localization.AtPrime m) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ (Ideal.primeCompl_le_nonZeroDivisors m)
    have hmap_ht : (I.map (algebraMap A (Localization.AtPrime m))).height = 1 := by
      rw [IsLocalization.height_map_of_disjoint m.primeCompl I hdisj, hht]
    have : UniqueFactorizationMonoid (Localization.AtPrime m) := hufd m
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hmap_ht
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime m) hle]
    exact ⟨1, by simp⟩

-- 6. Specialization to `A = Localization.Away x` and `I = P.map (algebraMap S A)`.
theorem invertible_map_away_of_height_eq_one
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsDomain S]
    {x : S} (hx : x ≠ 0)
    (P : Ideal S) [P.IsPrime] (hP : P.height = 1) (hxP : x ∉ P)
    (hufd : ∀ (p : Ideal S) [p.IsPrime], x ∉ p →
      UniqueFactorizationMonoid (Localization.AtPrime p)) :
    Module.Invertible (Localization.Away x)
      (P.map (algebraMap S (Localization.Away x))) := by
  let A := Localization.Away x
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing (.powers x) A inferInstance
  have : IsDomain A := IsLocalization.Away.isDomain A hx
  have hdisj : Disjoint ((Submonoid.powers x : Submonoid S) : Set S) (P : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr hxP
  let I : Ideal A := P.map (algebraMap S A)
  have : I.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers x) A P ‹P.IsPrime› hdisj
  have hI_ht : I.height = 1 := by
    rw [IsLocalization.height_map_of_disjoint (.powers x) P hdisj, hP]
  refine invertible_ideal_of_height_eq_one_of_localization_maximal_ufd I hI_ht (fun m _ => ?_)
  let p : Ideal S := m.comap (algebraMap S A)
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap (algebraMap S A)
  have hxp : x ∉ p := by
    intro hmem
    have hunit : IsUnit (algebraMap S A x) := IsLocalization.Away.algebraMap_isUnit x
    exact ‹m.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem m hmem hunit)
  have : IsLocalization.AtPrime (Localization.AtPrime m) p := by
    simpa [p, A] using IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (.powers x) (Localization.AtPrime m) m
  let e : Localization.AtPrime p ≃ₐ[S] Localization.AtPrime m :=
    IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Localization.AtPrime m)
  have : UniqueFactorizationMonoid (Localization.AtPrime p) := hufd p hxp
  exact e.toMulEquiv.uniqueFactorizationMonoid inferInstance

#print axioms invertible_of_isLocalized_maximal
#print axioms invertible_of_localization_maximal
#print axioms invertible_ideal_of_localization_maximal_isPrincipal
#print axioms invertible_ideal_of_height_eq_one_of_localization_maximal_ufd
#print axioms invertible_map_away_of_height_eq_one
