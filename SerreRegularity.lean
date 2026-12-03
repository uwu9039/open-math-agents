import FiniteFreeResolution
import ThreeDimAssembly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.Basis.VectorSpace

open IsLocalRing Module Ideal TensorProduct Function

namespace SerreHandoff

/-- Any module with a finite free resolution is finitely generated. -/
lemma finiteFreeRes_finite {R : Type} [CommRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M],
      FiniteFreeRes R n M → Module.Finite R M
  | 0, _, _, _, h => h.1
  | _ + 1, _, _, _, ⟨_, _, _, _, _, f, hf, _⟩ => Module.Finite.of_surjective f hf

/-- Any finitely generated `R`-module admits a surjection from `Fin r → R`. -/
lemma exists_finite_free_surj {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r : ℕ) (f : (Fin r → R) →ₗ[R] M), Function.Surjective f := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e := s.equivFin
  let g : (Fin s.card → R) →ₗ[R] M :=
    Fintype.linearCombination R (fun i : Fin s.card => (e.symm i : M))
  refine ⟨s.card, g, fun m => ?_⟩
  have hm : m ∈ Submodule.span R (Set.range fun i : Fin s.card => (e.symm i : M)) := by
    have hr : Set.range (fun i : Fin s.card => (e.symm i : M)) = (s : Set M) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).property
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    rw [hr, hs]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by simpa [g, Fintype.linearCombination_apply] using hc⟩

/-- Schanuel's Lemma for two surjective linear maps from projective modules. -/
lemma schanuel_nonempty {R : Type} [CommRing R]
    {N P₁ P₂ : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] N) (hf₁ : Function.Surjective f₁)
    (f₂ : P₂ →ₗ[R] N) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁)) := by
  let Q : Submodule R (P₁ × P₂) :=
    LinearMap.ker (f₁.comp (LinearMap.fst R P₁ P₂) - f₂.comp (LinearMap.snd R P₁ P₂))
  have hmemQ (p : P₁ × P₂) : p ∈ Q ↔ f₁ p.1 = f₂ p.2 := by
    simp [Q, LinearMap.mem_ker, sub_eq_zero]
  obtain ⟨s₂, hs₂⟩ := Module.projective_lifting_property f₁ f₂ hf₁
  obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property f₂ f₁ hf₂
  let e₂ : (LinearMap.ker f₁ × P₂) ≃ₗ[R] Q :=
    { toFun := fun ⟨⟨k, hk⟩, p₂⟩ => ⟨(k + s₂ p₂, p₂), by
        rw [hmemQ]
        simp [LinearMap.mem_ker.mp hk]
        exact LinearMap.congr_fun hs₂ p₂⟩
      invFun := fun ⟨⟨p₁, p₂⟩, hq⟩ => ⟨⟨p₁ - s₂ p₂, by
        rw [LinearMap.mem_ker, map_sub, (hmemQ _).mp hq]
        have h2 : f₁ (s₂ p₂) = f₂ p₂ := LinearMap.congr_fun hs₂ p₂
        rw [h2, sub_self]⟩, p₂⟩
      map_add' := fun _ _ => by ext <;> simp [add_assoc, add_left_comm]
      map_smul' := fun _ _ => by ext <;> simp [smul_add]
      left_inv := fun ⟨⟨k, hk⟩, p₂⟩ => by ext <;> simp
      right_inv := fun ⟨⟨p₁, p₂⟩, hq⟩ => by ext <;> simp }
  let e₁ : (LinearMap.ker f₂ × P₁) ≃ₗ[R] Q :=
    { toFun := fun ⟨⟨k, hk⟩, p₁⟩ => ⟨(p₁, k + s₁ p₁), by
        rw [hmemQ]
        simp [LinearMap.mem_ker.mp hk]
        exact (LinearMap.congr_fun hs₁ p₁).symm⟩
      invFun := fun ⟨⟨p₁, p₂⟩, hq⟩ => ⟨⟨p₂ - s₁ p₁, by
        rw [LinearMap.mem_ker, map_sub, ← (hmemQ _).mp hq]
        have h1 : f₂ (s₁ p₁) = f₁ p₁ := LinearMap.congr_fun hs₁ p₁
        rw [h1, sub_self]⟩, p₁⟩
      map_add' := fun _ _ => by ext <;> simp [add_assoc, add_left_comm]
      map_smul' := fun _ _ => by ext <;> simp [smul_add]
      left_inv := fun ⟨⟨k, hk⟩, p₁⟩ => by ext <;> simp
      right_inv := fun ⟨⟨p₁, p₂⟩, hq⟩ => by ext <;> simp }
  exact ⟨e₂.trans e₁.symm⟩

/-- Taking a direct product with a finite free module preserves `FiniteFreeRes`. -/
lemma finiteFreeRes_prod_free {R : Type} [CommRing R] :
    ∀ (n : ℕ) (F K : Type) [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Free R F]
      [AddCommGroup K] [Module R K],
      FiniteFreeRes R n K → FiniteFreeRes R n (K × F) := by
  intro n
  induction n with
  | zero =>
    intro F K _ _ _ _ _ _ hK
    obtain ⟨_, _⟩ := hK
    exact ⟨inferInstance, inferInstance⟩
  | succ _ _ =>
    intro F K _ _ _ _ _ _ hK
    obtain ⟨P, _, _, _, _, f, hf, hK'⟩ := hK
    let g : P × F →ₗ[R] K × F := LinearMap.prodMap f LinearMap.id
    have hg : Function.Surjective g := fun ⟨a, b⟩ => by
      obtain ⟨p, hp⟩ := hf a
      exact ⟨(p, b), by simp [g, hp]⟩
    let ek : LinearMap.ker g ≃ₗ[R] LinearMap.ker f :=
      { toFun := fun ⟨⟨p, _⟩, hpf⟩ => ⟨p, by
          have h1 := LinearMap.mem_ker.mp hpf
          simp [g] at h1
          exact h1.1⟩
        invFun := fun ⟨p, hp⟩ => ⟨(p, 0), by simp [g, LinearMap.mem_ker.mp hp]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨⟨_, _⟩, hpf⟩ => by
          have h1 := LinearMap.mem_ker.mp hpf
          simp [g] at h1
          ext
          · rfl
          · exact h1.2.symm
        right_inv := fun ⟨_, _⟩ => rfl }
    exact ⟨P × F, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
      finiteFreeRes_of_equiv ek.symm hK'⟩

/-- If `M` has a finite free resolution of length `n + 1` over a local ring `R` and `g : G →ₗ[R] M`
is surjective from a finite free `R`-module `G`, then `ker g` has a finite free resolution of
length `n`. -/
lemma finiteFreeRes_ker_of_succ {R : Type} [CommRing R] [IsLocalRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M]
      (G : Type) [AddCommGroup G] [Module R G] [Module.Finite R G] [Module.Free R G]
      (g : G →ₗ[R] M), Function.Surjective g →
      FiniteFreeRes R (n + 1) M → FiniteFreeRes R n (LinearMap.ker g) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ G _ _ _ _ g hg hres
    obtain ⟨F, _, _, _, _, f, hf, _, _⟩ := hres
    obtain ⟨e⟩ := schanuel_nonempty g hg f hf
    let i : LinearMap.ker g →ₗ[R] LinearMap.ker f × G :=
      e.toLinearMap.comp (LinearMap.inl R (LinearMap.ker g) F)
    let p : LinearMap.ker f × G →ₗ[R] LinearMap.ker g :=
      (LinearMap.fst R (LinearMap.ker g) F).comp e.symm.toLinearMap
    have hpi : p.comp i = LinearMap.id := by ext x; simp [p, i]
    have hprojK : Module.Projective R (LinearMap.ker g) := Module.Projective.of_split i p hpi
    have hfinK : Module.Finite R (LinearMap.ker g) :=
      Module.Finite.of_surjective p (Function.RightInverse.surjective (LinearMap.congr_fun hpi))
    have hflatK : Module.Flat R (LinearMap.ker g) := Module.Flat.of_projective
    exact ⟨hfinK, Module.free_of_flat_of_isLocalRing⟩
  | succ m ih =>
    intro M _ _ G _ _ _ _ g hg hres
    obtain ⟨F, _, _, _, _, f, hf, hKf⟩ := hres
    obtain ⟨e⟩ := schanuel_nonempty g hg f hf
    have hfinKf : Module.Finite R (LinearMap.ker f) :=
      finiteFreeRes_finite (m + 1) (LinearMap.ker f) hKf
    let _ : Module.Finite R (LinearMap.ker f × G) := inferInstance
    let p : LinearMap.ker f × G →ₗ[R] LinearMap.ker g :=
      (LinearMap.fst R (LinearMap.ker g) F).comp e.symm.toLinearMap
    have hfinKg : Module.Finite R (LinearMap.ker g) :=
      Module.Finite.of_surjective p (Prod.fst_surjective.comp e.symm.surjective)
    obtain ⟨r, g₁, hg₁⟩ := exists_finite_free_surj (R := R) (LinearMap.ker g)
    let Q := Fin r → R
    let h : Q × F →ₗ[R] LinearMap.ker f × G :=
      e.toLinearMap.comp (g₁.prodMap LinearMap.id)
    have hh : Function.Surjective h :=
      e.surjective.comp (fun ⟨a, b⟩ => by
        obtain ⟨q, hq⟩ := hg₁ a
        exact ⟨(q, b), by simp [hq]⟩)
    have hres_prod : FiniteFreeRes R (m + 1) (LinearMap.ker f × G) :=
      finiteFreeRes_prod_free (m + 1) G (LinearMap.ker f) hKf
    have hker_h : FiniteFreeRes R m (LinearMap.ker h) :=
      ih (LinearMap.ker f × G) (Q × F) h hh hres_prod
    let ek : LinearMap.ker h ≃ₗ[R] LinearMap.ker g₁ :=
      { toFun := fun ⟨⟨q, _⟩, hqp⟩ => ⟨q, by
          have h1 := LinearMap.mem_ker.mp hqp
          simp [h] at h1
          exact h1.1⟩
        invFun := fun ⟨q, hq⟩ => ⟨(q, 0), by
          simp [h, LinearMap.mem_ker.mp hq]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨⟨_, _⟩, hqp⟩ => by
          have h1 := LinearMap.mem_ker.mp hqp
          simp [h] at h1
          ext
          · rfl
          · exact h1.2.symm
        right_inv := fun ⟨_, _⟩ => rfl }
    exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, g₁, hg₁,
      finiteFreeRes_of_equiv ek hker_h⟩

/-- A direct factor of a module with a finite free resolution over a local ring also has a finite
free resolution of the same length. -/
lemma finiteFreeRes_of_prod_left {R : Type} [CommRing R] [IsLocalRing R] :
    ∀ (n : ℕ) (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
      FiniteFreeRes R n (A × B) → FiniteFreeRes R n A := by
  intro n
  induction n with
  | zero =>
    intro A B _ _ _ _ ⟨hfin, hfree⟩
    have hfinA : Module.Finite R A := Module.Finite.of_surjective (LinearMap.fst R A B) Prod.fst_surjective
    have hprojA : Module.Projective R A :=
      Module.Projective.of_split (LinearMap.inl R A B) (LinearMap.fst R A B)
        (by ext a; simp)
    have hflatA : Module.Flat R A := Module.Flat.of_projective
    exact ⟨hfinA, Module.free_of_flat_of_isLocalRing⟩
  | succ m ih =>
    intro A B _ _ _ _ hAB
    have hfinAB : Module.Finite R (A × B) := finiteFreeRes_finite (m + 1) (A × B) hAB
    have hfinA : Module.Finite R A :=
      Module.Finite.of_surjective (LinearMap.fst R A B) Prod.fst_surjective
    have hfinB : Module.Finite R B :=
      Module.Finite.of_surjective (LinearMap.snd R A B) Prod.snd_surjective
    obtain ⟨rA, fA, hfA⟩ := exists_finite_free_surj (R := R) A
    obtain ⟨rB, fB, hfB⟩ := exists_finite_free_surj (R := R) B
    let g : (Fin rA → R) × (Fin rB → R) →ₗ[R] A × B := fA.prodMap fB
    have hg : Function.Surjective g := fun ⟨a, b⟩ => by
      obtain ⟨xa, hxa⟩ := hfA a
      obtain ⟨xb, hxb⟩ := hfB b
      exact ⟨(xa, xb), by simp [g, hxa, hxb]⟩
    have hker_g : FiniteFreeRes R m (LinearMap.ker g) :=
      finiteFreeRes_ker_of_succ m (A × B) ((Fin rA → R) × (Fin rB → R)) g hg hAB
    let ek : LinearMap.ker g ≃ₗ[R] LinearMap.ker fA × LinearMap.ker fB :=
      { toFun := fun ⟨⟨xa, xb⟩, hx⟩ =>
          ⟨⟨xa, by
            have h1 := LinearMap.mem_ker.mp hx
            simp only [g, LinearMap.prodMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1
            exact h1.1⟩,
           ⟨xb, by
            have h1 := LinearMap.mem_ker.mp hx
            simp only [g, LinearMap.prodMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1
            exact h1.2⟩⟩
        invFun := fun ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩ => ⟨(xa, xb), by
          simp [g, LinearMap.mem_ker, LinearMap.mem_ker.mp hxa, LinearMap.mem_ker.mp hxb]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hkA : FiniteFreeRes R m (LinearMap.ker fA) :=
      ih (LinearMap.ker fA) (LinearMap.ker fB) (finiteFreeRes_of_equiv ek hker_g)
    exact ⟨Fin rA → R, inferInstance, inferInstance, inferInstance, inferInstance, fA, hfA, hkA⟩

/-- Every finitely generated module over a local ring has a minimal free cover
`φ : (Fin r → R) →ₗ[R] M` with `ker φ ⊆ maximalIdeal R • ⊤`. -/
lemma exists_minimal_free_cover {R : Type} [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r : ℕ) (φ : (Fin r → R) →ₗ[R] M),
      Function.Surjective φ ∧ ∀ v ∈ LinearMap.ker φ, ∀ i : Fin r, v i ∈ maximalIdeal R := by
  classical
  obtain ⟨s, hscard, hsspan⟩ :=
    (Module.Finite.fg_top (R := R) (M := M)).exists_span_finset_card_eq_spanFinrank
  let e : Fin s.card ≃ s := s.equivFin.symm
  let φ : (Fin s.card → R) →ₗ[R] M :=
    Fintype.linearCombination R (fun i : Fin s.card => (e i : M))
  have hφ_surj : Function.Surjective φ := fun m => by
    have hm : m ∈ Submodule.span R (Set.range fun i : Fin s.card => (e i : M)) := by
      have hr : Set.range (fun i : Fin s.card => (e i : M)) = (s : Set M) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).property
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      rw [hr, hsspan]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, by simpa [φ, Fintype.linearCombination_apply] using hc⟩
  refine ⟨s.card, φ, hφ_surj, fun v hv j => ?_⟩
  by_contra hnj
  have hu : IsUnit (v j) := IsLocalRing.notMem_maximalIdeal.mp hnj
  obtain ⟨u, hu_eq⟩ := hu
  have hsum0 : ∑ i : Fin s.card, v i • (e i : M) = 0 := by
    simpa [φ, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hv
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => v i • (e i : M)) (Finset.mem_univ j)
  rw [hsum0] at hsplit
  have hvj_eq : v j • (e j : M) = - ∑ i ∈ Finset.univ.erase j, v i • (e i : M) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hej_eq : (e j : M) =
      ∑ i ∈ Finset.univ.erase j, (-(↑u⁻¹ : R) * v i) • (e i : M) := by
    have h1 := congrArg (fun m : M => ((u⁻¹ : Rˣ) : R) • m) hvj_eq
    rw [smul_smul, ← hu_eq, Units.inv_mul, one_smul, smul_neg, Finset.smul_sum] at h1
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← neg_smul, neg_mul]
  let s' := s.erase (e j : M)
  have hej_mem : (e j : M) ∈ Submodule.span R (s' : Set M) := by
    rw [hej_eq]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hne : (e i : M) ≠ (e j : M) := fun h => hij (e.injective (Subtype.ext h))
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, (e i).property⟩)
  have hs'_top : Submodule.span R (s' : Set M) = ⊤ := by
    rw [eq_top_iff, ← hsspan, Submodule.span_le]
    intro x hx
    by_cases hxj : x = (e j : M)
    · rw [hxj]; exact hej_mem
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxj, hx⟩))
  have hle : (⊤ : Submodule R M).spanFinrank ≤ s'.card := by
    rw [← hs'_top]
    simpa [Set.ncard_coe_finset] using
      Submodule.spanFinrank_span_le_ncard_of_finite (s' : Set M).toFinite
  have hs'_card : s'.card + 1 = s.card := Finset.card_erase_add_one (e j).property
  omega

/-- If a nonzero element `z` annihilates `maximalIdeal R`, then every finite free resolution over
`R` collapses to length `0` (i.e., every module with `FiniteFreeRes` is free). -/
lemma finiteFreeRes_zero_of_annihilator {R : Type} [CommRing R] [IsLocalRing R]
    (z : R) (hz : z ≠ 0) (hzm : ∀ a ∈ maximalIdeal R, a * z = 0) :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module R M],
      FiniteFreeRes R k M → FiniteFreeRes R 0 M := by
  intro k
  induction k with
  | zero => intro M _ _ h; exact h
  | succ m ih =>
    intro M _ _ hM
    have hfinM : Module.Finite R M := finiteFreeRes_finite (m + 1) M hM
    obtain ⟨r, φ, hφ_surj, hφ_min⟩ := exists_minimal_free_cover (R := R) M
    have hker_res : FiniteFreeRes R m (LinearMap.ker φ) :=
      finiteFreeRes_ker_of_succ m M (Fin r → R) φ hφ_surj hM
    obtain ⟨hfinK, hfreeK⟩ := ih (LinearMap.ker φ) hker_res
    have hzK : ∀ w : LinearMap.ker φ, z • w = 0 := fun w => by
      ext i
      show z * w.1 i = 0
      rw [mul_comm]
      exact hzm (w.1 i) (hφ_min w.1 w.2 i)
    let b := Module.Free.chooseBasis R (LinearMap.ker φ)
    have hempty : IsEmpty (Module.Free.ChooseBasisIndex R (LinearMap.ker φ)) := by
      refine ⟨fun idx => ?_⟩
      have h1 : b.repr (z • b idx) idx = 0 := by rw [hzK (b idx), map_zero, Finsupp.zero_apply]
      rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
      exact hz h1
    have hsub : Subsingleton (LinearMap.ker φ) :=
      ⟨fun x y => b.repr.injective (Finsupp.ext fun i => (hempty.false i).elim)⟩
    have hker_bot : LinearMap.ker φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h0 : (⟨v, hv⟩ : LinearMap.ker φ) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val h0
    have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker_bot
    exact finiteFreeRes_of_equiv (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
      ⟨(inferInstance : Module.Finite R (Fin r → R)), (inferInstance : Module.Free R (Fin r → R))⟩

/-- If `R ⧸ maximalIdeal R` is free over `R`, then `maximalIdeal R = ⊥`. -/
lemma maximalIdeal_eq_bot_of_finiteFreeRes_zero {R : Type} [CommRing R] [IsLocalRing R]
    (h : FiniteFreeRes R 0 (R ⧸ maximalIdeal R)) : maximalIdeal R = ⊥ := by
  obtain ⟨_, hfree⟩ := h
  let b := Module.Free.chooseBasis R (R ⧸ maximalIdeal R)
  have hne : Nonempty (Module.Free.ChooseBasisIndex R (R ⧸ maximalIdeal R)) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hsub : Subsingleton (R ⧸ maximalIdeal R) :=
      ⟨fun x y => b.repr.injective (Finsupp.ext fun i => (hempty.false i).elim)⟩
    exact absurd (@Subsingleton.elim _ hsub (1 : R ⧸ maximalIdeal R) 0) one_ne_zero
  obtain ⟨idx⟩ := hne
  rw [Submodule.eq_bot_iff]
  intro a ha
  have ha0 : a • b idx = 0 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (b idx)
    rw [← hr]
    change Ideal.Quotient.mk (maximalIdeal R) (a * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ ha)
  have hrepr : b.repr (a • b idx) idx = 0 := by rw [ha0, map_zero, Finsupp.zero_apply]
  rwa [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrepr

/-- Every element of `(R ⧸ I) ⊗[R] N` is a pure tensor `1 ⊗ₜ[R] n`. -/
lemma exists_one_tmul_eq {R : Type} [CommRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] (w : (R ⧸ I) ⊗[R] M) :
    ∃ z : M, (1 : R ⧸ I) ⊗ₜ[R] z = w := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c z =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a • z, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨z₁, hz₁⟩ := ih₁
    obtain ⟨z₂, hz₂⟩ := ih₂
    exact ⟨z₁ + z₂, by rw [TensorProduct.tmul_add, hz₁, hz₂]⟩

/-- `(1 : R ⧸ I) ⊗ₜ[R] m = 0` implies `m ∈ I • ⊤`. -/
lemma mem_ideal_smul_top_of_one_tmul_eq_zero {R : Type} [CommRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] {m : M}
    (h0 : (1 : R ⧸ I) ⊗ₜ[R] m = 0) : m ∈ I • (⊤ : Submodule R M) := by
  let f₀ : R →ₗ[R] M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
    { toFun := fun a =>
        { toFun := fun z => Submodule.Quotient.mk (a • z)
          map_add' := fun z₁ z₂ => by simp [smul_add]
          map_smul' := fun s z => by simp only [RingHom.id_apply, smul_comm a s z]; rfl }
      map_add' := fun a₁ a₂ => by ext z; simp [add_smul]
      map_smul' := fun s a => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          mul_smul, RingHom.id_apply]
        rfl }
  let f : (R ⧸ I) →ₗ[R] M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
    Submodule.liftQ I f₀ (fun a ha => by
      rw [LinearMap.mem_ker]
      ext z
      simp only [f₀, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top))
  have hf0 := congrArg (TensorProduct.lift f) h0
  simp only [TensorProduct.lift.tmul, map_zero] at hf0
  have h1 : f (1 : R ⧸ I) m = Submodule.Quotient.mk m := by
    change f (Submodule.Quotient.mk (1 : R)) m = _
    rw [Submodule.liftQ_apply]
    simp [f₀]
  rw [h1] at hf0
  exact (Submodule.Quotient.mk_eq_zero _).mp hf0

lemma mem_span_singleton_smul_top_iff {R : Type} [CommRing R] (x : R)
    {M : Type} [AddCommGroup M] [Module R M] (m : M) :
    m ∈ (Ideal.span {x} : Ideal R) • (⊤ : Submodule R M) ↔ ∃ y : M, x • y = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro a ha n _
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨c • n, by rw [smul_smul]⟩
    · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, by rw [smul_add]⟩
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- When `M` is `x`-regular and `f : F →ₗ[R] M` is surjective, tensoring the short exact sequence
`0 → ker f → F → M → 0` with `R ⧸ (x)` preserves exactness at `ker f`. -/
noncomputable def baseChangeKerEquiv {R : Type} [CommRing R] (x : R)
    {F M : Type} [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    (hregM : ∀ m : M, x • m = 0 → m = 0)
    (f : F →ₗ[R] M) (hf : Function.Surjective f)
    (h1tmul : ∀ v : F, (1 : R ⧸ Ideal.span ({x} : Set R)) ⊗ₜ[R] v = 0 →
      ∃ w : F, x • w = v) :
    ((R ⧸ Ideal.span ({x} : Set R)) ⊗[R] LinearMap.ker f) ≃ₗ[R ⧸ Ideal.span ({x} : Set R)]
      LinearMap.ker (LinearMap.baseChange (R ⧸ Ideal.span ({x} : Set R)) f) := by
  let I := Ideal.span ({x} : Set R)
  let R' := R ⧸ I
  let L := LinearMap.ker f
  let fq := LinearMap.baseChange R' f
  let ιq : (R' ⊗[R] L) →ₗ[R'] LinearMap.ker fq :=
    LinearMap.codRestrict (LinearMap.ker fq) (LinearMap.baseChange R' L.subtype) (fun t => by
      rw [LinearMap.mem_ker]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c y =>
        simp only [LinearMap.baseChange_tmul, Submodule.coe_subtype, fq]
        rw [LinearMap.mem_ker.mp y.property, TensorProduct.tmul_zero]
      | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂])
  have hx0 : x • (1 : R') = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hιq_bij : Function.Bijective ιq := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro t ht
      obtain ⟨y, rfl⟩ := exists_one_tmul_eq I t
      have h0 : (1 : R') ⊗ₜ[R] y.val = 0 := congrArg Subtype.val ht
      obtain ⟨w, hw⟩ := h1tmul y.val h0
      have hw_L : w ∈ L := by
        rw [LinearMap.mem_ker]
        apply hregM (f w)
        rw [← map_smul, hw]
        exact LinearMap.mem_ker.mp y.property
      have hy' : y = x • ⟨w, hw_L⟩ := Subtype.ext hw.symm
      rw [hy', ← TensorProduct.smul_tmul, hx0, TensorProduct.zero_tmul]
    · rintro ⟨u, hu⟩
      obtain ⟨v, rfl⟩ := exists_one_tmul_eq I u
      have h0 : (1 : R') ⊗ₜ[R] f v = 0 := LinearMap.mem_ker.mp hu
      have hmemI : f v ∈ I • (⊤ : Submodule R M) := mem_ideal_smul_top_of_one_tmul_eq_zero I h0
      obtain ⟨m, hm⟩ := (mem_span_singleton_smul_top_iff x (f v)).mp hmemI
      obtain ⟨w, rfl⟩ := hf m
      have hv_mem : v - x • w ∈ L := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hm, sub_self]
      refine ⟨(1 : R') ⊗ₜ[R] ⟨v - x • w, hv_mem⟩, Subtype.ext ?_⟩
      change (1 : R') ⊗ₜ[R] (v - x • w) = (1 : R') ⊗ₜ[R] v
      rw [TensorProduct.tmul_sub, ← TensorProduct.smul_tmul, hx0, TensorProduct.zero_tmul, sub_zero]
  exact LinearEquiv.ofBijective ιq hιq_bij

lemma coe_baseChangeKerEquiv_tmul {R : Type} [CommRing R] (x : R)
    {F M : Type} [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    (hregM : ∀ m : M, x • m = 0 → m = 0)
    (f : F →ₗ[R] M) (hf : Function.Surjective f)
    (h1tmul : ∀ v : F, (1 : R ⧸ Ideal.span ({x} : Set R)) ⊗ₜ[R] v = 0 →
      ∃ w : F, x • w = v)
    (c : R ⧸ Ideal.span ({x} : Set R)) (y : LinearMap.ker f) :
    ((baseChangeKerEquiv x hregM f hf h1tmul (c ⊗ₜ[R] y) :
      LinearMap.ker (LinearMap.baseChange (R ⧸ Ideal.span ({x} : Set R)) f)) :
      (R ⧸ Ideal.span ({x} : Set R)) ⊗[R] F) = c ⊗ₜ[R] y.1 :=
  rfl

lemma quot_smul_one_eq_mk {R : Type} [CommRing R] (I : Ideal R) (a : R) :
    a • (1 : R ⧸ I) = Ideal.Quotient.mk I a := by
  rw [Algebra.smul_def, mul_one]
  rfl

lemma one_tmul_eq_zero_of_free {R : Type} [CommRing R] (x : R)
    {F : Type} [AddCommGroup F] [Module R F] [Module.Free R F]
    (v : F) (h0 : (1 : R ⧸ Ideal.span ({x} : Set R)) ⊗ₜ[R] v = 0) :
    ∃ w : F, x • w = v :=
  (mem_span_singleton_smul_top_iff x v).mp (mem_ideal_smul_top_of_one_tmul_eq_zero _ h0)

lemma smul_regular_of_free_of_nonZeroDivisor {R : Type} [CommRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R) {F : Type} [AddCommGroup F] [Module R F] [Module.Free R F] :
    ∀ v : F, x • v = 0 → v = 0 := by
  intro v hv
  let b := Module.Free.chooseBasis R F
  have h1 : ∀ i, b.repr v i = 0 := fun i => by
    have hi : x * b.repr v i = 0 := by
      have h0 := congrArg (fun u => b.repr u i) hv
      simpa [map_smul, Finsupp.smul_apply, smul_eq_mul] using h0
    exact (mem_nonZeroDivisors_iff.mp hx).1 (b.repr v i) (by simpa [mul_comm] using hi)
  apply b.repr.injective
  ext i
  simp [h1 i]

/-- Base change along `R → R ⧸ (x)` preserves `FiniteFreeRes` for `x`-regular modules when `x` is
a nonzerodivisor on `R`. -/
lemma finiteFreeRes_baseChange_quot {R : Type} [CommRing R] {x : R} (hx : x ∈ nonZeroDivisors R) :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module R M],
      (∀ m : M, x • m = 0 → m = 0) →
      FiniteFreeRes R k M →
      FiniteFreeRes (R ⧸ Ideal.span ({x} : Set R)) k ((R ⧸ Ideal.span ({x} : Set R)) ⊗[R] M) := by
  intro k
  let I := Ideal.span ({x} : Set R)
  let R' := R ⧸ I
  induction k with
  | zero =>
    intro M _ _ _ ⟨hfin, hfree⟩
    have hfin' : Module.Finite R' (R' ⊗[R] M) := inferInstance
    let b := Module.Free.chooseBasis R M
    have hfree' : Module.Free R' (R' ⊗[R] M) := Module.Free.of_basis (b.baseChange R')
    exact ⟨hfin', hfree'⟩
  | succ m ih =>
    intro M _ _ hregM ⟨F, _, _, hfinF, hfreeF, f, hf, hK⟩
    have hregF : ∀ v : F, x • v = 0 → v = 0 := smul_regular_of_free_of_nonZeroDivisor hx
    have hregK : ∀ w : LinearMap.ker f, x • w = 0 → w = 0 := fun w hw => by
      ext
      exact hregF w.1 (congrArg Subtype.val hw)
    have hfin' : Module.Finite R' (R' ⊗[R] F) := inferInstance
    let bF := Module.Free.chooseBasis R F
    have hfree' : Module.Free R' (R' ⊗[R] F) := Module.Free.of_basis (bF.baseChange R')
    let fq := LinearMap.baseChange R' f
    have hfq : Function.Surjective fq := LinearMap.lTensor_surjective R' hf
    let e := baseChangeKerEquiv x hregM f hf (one_tmul_eq_zero_of_free x)
    have hK' : FiniteFreeRes R' m (R' ⊗[R] LinearMap.ker f) := ih (LinearMap.ker f) hregK hK
    exact ⟨R' ⊗[R] F, inferInstance, inferInstance, hfin', hfree', fq, hfq,
      finiteFreeRes_of_equiv e hK'⟩

/-- Descent of `FiniteFreeRes` from `R ⧸ (x)` to `R` for a finitely generated `x`-regular
`R`-module, where `x ∈ maximalIdeal R ∩ nonZeroDivisors R`. -/
theorem finiteFreeRes_of_baseChange_quot {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx_nzd : x ∈ nonZeroDivisors R) :
    ∀ (k : ℕ) (K : Type) [AddCommGroup K] [Module R K] [Module.Finite R K],
      (∀ y : K, x • y = 0 → y = 0) →
      FiniteFreeRes (R ⧸ Ideal.span ({x} : Set R)) k ((R ⧸ Ideal.span ({x} : Set R)) ⊗[R] K) →
      FiniteFreeRes R k K := by
  let I := Ideal.span ({x} : Set R)
  let R' := R ⧸ I
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
  let _ : Nontrivial R' := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let _ : IsLocalRing R' := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal R' :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  intro k
  induction k with
  | zero =>
    intro K _ _ _ hregK ⟨hfin_q, hfree_q⟩
    obtain ⟨r, φ, hφ_surj, hφ_min⟩ := exists_minimal_free_cover (R := R) K
    let F := Fin r → R
    let L := LinearMap.ker φ
    let φ' : (R' ⊗[R] F) →ₗ[R'] (R' ⊗[R] K) := LinearMap.baseChange R' φ
    have hφ'_surj : Function.Surjective φ' := LinearMap.lTensor_surjective R' hφ_surj
    let _ : Module.Projective R' (R' ⊗[R] K) := inferInstance
    obtain ⟨s, hs⟩ := φ'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hφ'_surj)
    have hφ's : ∀ u, φ' (s u) = u := LinearMap.congr_fun hs
    let π' : (R' ⊗[R] F) →ₗ[R'] (R' ⊗[R] F) := LinearMap.id - s.comp φ'
    have hπ'_mem (u : R' ⊗[R] F) : π' u ∈ LinearMap.ker φ' := by
      rw [LinearMap.mem_ker]
      simp [π', hφ's]
    let e := baseChangeKerEquiv x hregK φ hφ_surj (one_tmul_eq_zero_of_free x)
    have hker'_le : LinearMap.ker φ' ≤ maximalIdeal R' • LinearMap.ker φ' := by
      intro w hw
      obtain ⟨t, ht⟩ := e.surjective ⟨w, hw⟩
      obtain ⟨⟨v, hvL⟩, rfl⟩ := exists_one_tmul_eq I t
      have hw_val : w = (1 : R') ⊗ₜ[R] v :=
        (congrArg Subtype.val ht.symm).trans
          (coe_baseChangeKerEquiv_tmul x hregK φ hφ_surj (one_tmul_eq_zero_of_free x) 1 ⟨v, hvL⟩)
      have hπw : π' w = w := by
        simp [π', LinearMap.mem_ker.mp hw]
      have hv_sum : v = ∑ i : Fin r, v i • Pi.single i (1 : R) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have htmul_sum : (1 : R') ⊗ₜ[R] v =
          ∑ i : Fin r, Ideal.Quotient.mk I (v i) • ((1 : R') ⊗ₜ[R] Pi.single i (1 : R)) := by
        conv_lhs => rw [hv_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.smul_tmul, quot_smul_one_eq_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hπw, hw_val, htmul_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      have hvi_mem : Ideal.Quotient.mk I (v i) ∈ maximalIdeal R' := by
        rw [← hm_map]
        exact Ideal.mem_map_of_mem _ (hφ_min v hvL i)
      exact Submodule.smul_mem_smul hvi_mem (hπ'_mem _)
    have hfin_F' : Module.Finite R' (R' ⊗[R] F) := inferInstance
    let _ : IsNoetherian R' (R' ⊗[R] F) := isNoetherian_of_isNoetherianRing_of_finite R' (R' ⊗[R] F)
    have hker'_bot : LinearMap.ker φ' = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R') (LinearMap.ker φ')
        (IsNoetherian.noetherian (LinearMap.ker φ')) hker'_le
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R') bot_ne_top).ge
    have hker_le : L ≤ maximalIdeal R • L := by
      intro v hvL
      have h10' : (1 : R') ⊗ₜ[R] v = 0 := by
        have hmem : (1 : R') ⊗ₜ[R] v ∈ LinearMap.ker φ' := by
          rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hvL,
            TensorProduct.tmul_zero]
        rwa [hker'_bot, Submodule.mem_bot] at hmem
      obtain ⟨w, hw⟩ := one_tmul_eq_zero_of_free x v h10'
      have hwL : w ∈ L := by
        rw [LinearMap.mem_ker]
        apply hregK (φ w)
        rw [← map_smul, hw]
        exact LinearMap.mem_ker.mp hvL
      rw [← hw]
      exact Submodule.smul_mem_smul hx hwL
    let _ : IsNoetherian R F := isNoetherian_of_isNoetherianRing_of_finite R F
    have hL_bot : L = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) L
        (IsNoetherian.noetherian L) hker_le
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
    have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp hL_bot
    exact finiteFreeRes_of_equiv (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
      ⟨(inferInstance : Module.Finite R (Fin r → R)), (inferInstance : Module.Free R (Fin r → R))⟩
  | succ m ih =>
    intro K _ _ _ hregK hresK
    obtain ⟨r, g, hg⟩ := exists_finite_free_surj (R := R) K
    let G := Fin r → R
    let L := LinearMap.ker g
    let _ : IsNoetherian R G := isNoetherian_of_isNoetherianRing_of_finite R G
    let _ : Module.Finite R L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    have hregL : ∀ y : L, x • y = 0 → y = 0 := fun y hy => by
      ext i
      have hi : x * y.1 i = 0 := congrFun (congrArg Subtype.val hy) i
      exact (mem_nonZeroDivisors_iff.mp hx_nzd).1 (y.1 i) (by simpa [mul_comm] using hi)
    let gq : (R' ⊗[R] G) →ₗ[R'] (R' ⊗[R] K) := LinearMap.baseChange R' g
    have hgq : Function.Surjective gq := LinearMap.lTensor_surjective R' hg
    have hfin_G' : Module.Finite R' (R' ⊗[R] G) := inferInstance
    let bG := Module.Free.chooseBasis R G
    have hfree_G' : Module.Free R' (R' ⊗[R] G) := Module.Free.of_basis (bG.baseChange R')
    have hker_gq : FiniteFreeRes R' m (LinearMap.ker gq) :=
      finiteFreeRes_ker_of_succ m (R' ⊗[R] K) (R' ⊗[R] G) gq hgq hresK
    let e := baseChangeKerEquiv x hregK g hg (one_tmul_eq_zero_of_free x)
    have hresL : FiniteFreeRes R' m (R' ⊗[R] L) := finiteFreeRes_of_equiv e.symm hker_gq
    exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
      ih L hregL hresL⟩

/-- Kaplansky's splitting lemma: if `x ∈ maximalIdeal R \ maximalIdeal R ^ 2`, then
`(R ⧸ (x)) ⊗[R] maximalIdeal R ≃ₗ[R ⧸ (x)] (R' ⧸ maximalIdeal R') × maximalIdeal R'`
where `R' = R ⧸ (x)`. -/
theorem tensor_maximalIdeal_equiv_residue_prod_maximalIdeal
    (R : Type) [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let I := Ideal.span ({x} : Set R)
    let R' := R ⧸ I
    let _ : Nontrivial R' := Ideal.Quotient.nontrivial_iff.mpr
      (fun h => (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
    let _ : IsLocalRing R' :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    Nonempty ((R' ⊗[R] maximalIdeal R) ≃ₗ[R'] (R' ⧸ maximalIdeal R') × maximalIdeal R') := by
  classical
  intro I R' _ _
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal R' :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have h_lift_mem : ∀ {r : R}, Ideal.Quotient.mk I r ∈ maximalIdeal R' → r ∈ maximalIdeal R := by
    intro r hr
    rw [← hm_map, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hr
    obtain ⟨a, ha, har⟩ := hr
    have hra : r - a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, har, sub_self])
    simpa using Ideal.add_mem _ (hI_le hra) ha
  -- Residue field ring equivalence `ResidueField R ≃+* (R' ⧸ maximalIdeal R')`.
  let e_res : ResidueField R ≃+* (R' ⧸ maximalIdeal R') :=
    ((Ideal.quotEquivOfEq (rfl : maximalIdeal R = maximalIdeal R)).trans
      (DoubleQuot.quotQuotEquivQuotOfLE (R := R) hI_le).symm).trans
      (Ideal.quotEquivOfEq hm_map)
  have he_res_mk (r : R) :
      e_res (IsLocalRing.residue R r) = Ideal.Quotient.mk (maximalIdeal R') (Ideal.Quotient.mk I r) := by
    change (Ideal.quotEquivOfEq hm_map)
      ((DoubleQuot.quotQuotEquivQuotOfLE hI_le).symm (Ideal.Quotient.mk (maximalIdeal R) r)) = _
    rw [DoubleQuot.quotQuotEquivQuotOfLE_symm_mk]
    rfl
  -- Linear functional `ℓ : CotangentSpace R →ₗ[ResidueField R] ResidueField R` sending `toCotangent ⟨x, hx⟩ ↦ 1`.
  let v_cot : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
  have hv_cot : v_cot ≠ 0 := by
    intro h0
    rw [Ideal.toCotangent_eq_zero] at h0
    exact hx2 (by simpa [pow_two] using h0)
  let b := Module.Basis.ofVectorSpace (ResidueField R) (CotangentSpace R)
  have hex_i : ∃ i, b.repr v_cot i ≠ 0 := by
    by_contra! hall
    apply hv_cot
    apply b.repr.injective
    ext i
    simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hex_i
  let ℓ : CotangentSpace R →ₗ[ResidueField R] ResidueField R :=
    (b.repr v_cot i₀)⁻¹ • b.coord i₀
  have hℓ_v : ℓ v_cot = 1 := by
    simp [ℓ, b.coord_apply, inv_mul_cancel₀ hi₀]
  -- Build `ψ₀ : maximalIdeal R →ₗ[R] (R' ⧸ maximalIdeal R')` and lift to `ψ`.
  let ψ₀ : maximalIdeal R →ₗ[R] (R' ⧸ maximalIdeal R') :=
    { toFun := fun a => e_res (ℓ ((maximalIdeal R).toCotangent a))
      map_add' := fun a₁ a₂ => by simp [map_add]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, map_smul]
        have hsm : r • (maximalIdeal R).toCotangent a =
            (IsLocalRing.residue R r) • (maximalIdeal R).toCotangent a := rfl
        rw [hsm, map_smul, smul_eq_mul, map_mul, he_res_mk]
        rw [Algebra.smul_def, IsScalarTower.algebraMap_eq R R' (R' ⧸ maximalIdeal R')]
        rfl }
  let ψ : (R' ⊗[R] maximalIdeal R) →ₗ[R'] (R' ⧸ maximalIdeal R') :=
    LinearMap.liftBaseChange R' ψ₀
  -- Build `q₀ : maximalIdeal R →ₗ[R] maximalIdeal R'` and lift to `q`.
  let q₀ : maximalIdeal R →ₗ[R] maximalIdeal R' :=
    { toFun := fun ⟨a, ha⟩ => ⟨Ideal.Quotient.mk I a, by
        rw [← hm_map]
        exact Ideal.mem_map_of_mem _ ha⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r ⟨a, ha⟩ => by
        ext
        change Ideal.Quotient.mk I (r * a) = r • Ideal.Quotient.mk I a
        rw [map_mul, Algebra.smul_def]
        rfl }
  let q : (R' ⊗[R] maximalIdeal R) →ₗ[R'] maximalIdeal R' :=
    LinearMap.liftBaseChange R' q₀
  have hq_surj : Function.Surjective q := fun ⟨y, hy⟩ => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ maximalIdeal R := h_lift_mem hy
    refine ⟨(1 : R') ⊗ₜ[R] (⟨a, ha⟩ : maximalIdeal R), ?_⟩
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  let v₀ : R' ⊗[R] maximalIdeal R := (1 : R') ⊗ₜ[R] (⟨x, hx⟩ : maximalIdeal R)
  have hq_v₀ : q v₀ = 0 := by
    ext
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    change Ideal.Quotient.mk I x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hψ_v₀ : ψ v₀ = 1 := by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    simp [ψ₀, v_cot, hℓ_v]
  have hsmul_v₀ : ∀ r' ∈ maximalIdeal R', r' • v₀ = 0 := by
    intro r' hr'
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r'
    have hb : b ∈ maximalIdeal R := h_lift_mem hr'
    have h1 : (Ideal.Quotient.mk I b) • v₀ = (1 : R') ⊗ₜ[R] (b • (⟨x, hx⟩ : maximalIdeal R)) := by
      change (Ideal.Quotient.mk I b) • ((1 : R') ⊗ₜ[R] (⟨x, hx⟩ : maximalIdeal R)) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← quot_smul_one_eq_mk,
        TensorProduct.smul_tmul]
    have h2 : b • (⟨x, hx⟩ : maximalIdeal R) = x • (⟨b, hb⟩ : maximalIdeal R) := by
      ext; simp [smul_eq_mul, mul_comm]
    have hx0 : x • (1 : R') = 0 := by
      rw [quot_smul_one_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h1, h2, ← TensorProduct.smul_tmul, hx0, TensorProduct.zero_tmul]
  have hker_q : ∀ t ∈ LinearMap.ker q, ∃ r' : R', t = r' • v₀ := by
    intro t ht
    obtain ⟨⟨a, ha⟩, rfl⟩ := exists_one_tmul_eq I t
    have hqt : q ((1 : R') ⊗ₜ[R] (⟨a, ha⟩ : maximalIdeal R)) = 0 := LinearMap.mem_ker.mp ht
    rw [LinearMap.liftBaseChange_tmul, one_smul] at hqt
    have hqa : Ideal.Quotient.mk I a = 0 := congrArg Subtype.val hqt
    have haI : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hqa
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp haI
    refine ⟨Ideal.Quotient.mk I r, ?_⟩
    change (1 : R') ⊗ₜ[R] (⟨x * r, ha⟩ : maximalIdeal R) =
      (Ideal.Quotient.mk I r) • ((1 : R') ⊗ₜ[R] (⟨x, hx⟩ : maximalIdeal R))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← quot_smul_one_eq_mk,
      TensorProduct.smul_tmul]
    congr 1
    ext
    simp [smul_eq_mul, mul_comm]
  let Φ : (R' ⊗[R] maximalIdeal R) →ₗ[R'] (R' ⧸ maximalIdeal R') × maximalIdeal R' :=
    ψ.prod q
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro t ht
      have hqt : t ∈ LinearMap.ker q := LinearMap.mem_ker.mpr (congrArg Prod.snd ht)
      have hψt : ψ t = 0 := congrArg Prod.fst ht
      obtain ⟨r', rfl⟩ := hker_q t hqt
      rw [map_smul, hψ_v₀, Algebra.smul_def, mul_one] at hψt
      have hr' : r' ∈ maximalIdeal R' := Ideal.Quotient.eq_zero_iff_mem.mp hψt
      exact hsmul_v₀ r' hr'
    · rintro ⟨c, y⟩
      obtain ⟨t₁, ht₁⟩ := hq_surj y
      obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (c - ψ t₁)
      refine ⟨t₁ + r' • v₀, Prod.ext ?_ ?_⟩
      · simp [Φ, map_add, map_smul, hψ_v₀, Algebra.smul_def, hr']
      · simp [Φ, map_add, map_smul, ht₁, hq_v₀]
  exact ⟨LinearEquiv.ofBijective Φ hΦ_bij⟩

/-- **Serre's Regularity Criterion**: any Noetherian local ring whose residue field has a finite
free resolution is a regular local ring. -/
theorem isRegularLocalRing_of_finiteFreeRes_residue :
    ∀ (n : ℕ) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      FiniteFreeRes R n (R ⧸ maximalIdeal R) → IsRegularLocalRing R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ _ h0
    have hm_bot : maximalIdeal R = ⊥ := maximalIdeal_eq_bot_of_finiteFreeRes_zero h0
    let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot).toField
    infer_instance
  | succ m ih =>
    classical
    intro R _ _ _ hsucc
    by_cases hm_bot : maximalIdeal R = ⊥
    · let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot).toField
      infer_instance
    · have hm_not_sq : ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
        intro hle
        exact hm_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
          (IsNoetherian.noetherian _) (by simpa [smul_eq_mul, pow_two] using hle)
          (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge)
      have hm_not_assoc : ∀ p ∈ associatedPrimes R R, ¬ (maximalIdeal R ≤ p) := by
        intro p hp hle
        change IsAssociatedPrime p R at hp
        rw [isAssociatedPrime_iff] at hp
        obtain ⟨hp_prime, z, rfl⟩ := hp
        have hz_ne : z ≠ 0 := by
          rintro rfl
          have h1 : (1 : R) ∈ Submodule.colon (⊥ : Submodule R R) ({0} : Set R) := by
            simp [Submodule.mem_colon_singleton]
          exact hp_prime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        have hzm : ∀ a ∈ maximalIdeal R, a * z = 0 := fun a ha => by
          have ha' : a ∈ Submodule.colon (⊥ : Submodule R R) ({z} : Set R) := hle ha
          simpa [Submodule.mem_colon_singleton, smul_eq_mul] using ha'
        have h0 : FiniteFreeRes R 0 (R ⧸ maximalIdeal R) :=
          finiteFreeRes_zero_of_annihilator z hz_ne hzm (m + 1) (R ⧸ maximalIdeal R) hsucc
        exact hm_bot (maximalIdeal_eq_bot_of_finiteFreeRes_zero h0)
      have hfin : (insert (maximalIdeal R ^ 2) (associatedPrimes R R)).Finite :=
        (associatedPrimes.finite R R).insert _
      have hex : ∃ x ∈ maximalIdeal R,
          x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ associatedPrimes R R, x ∉ p := by
        by_contra! hall
        have hsub : (maximalIdeal R : Set R) ⊆
            ⋃ I ∈ insert (maximalIdeal R ^ 2) (associatedPrimes R R), (I : Set R) := by
          intro x hx
          by_cases hx2 : x ∈ maximalIdeal R ^ 2
          · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
          · obtain ⟨p, hp, hxp⟩ := hall x hx hx2
            exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
        have havoid := Ideal.subset_union_prime_finite (I := maximalIdeal R) hfin
          (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
          (fun I hI hne1 _ => by
            rcases Set.mem_insert_iff.mp hI with rfl | hmem
            · exact (hne1 rfl).elim
            · change IsAssociatedPrime I R at hmem
              exact (isAssociatedPrime_iff.mp hmem).1)
        obtain ⟨I, hI, hle⟩ := havoid.mp hsub
        rcases Set.mem_insert_iff.mp hI with rfl | hmem
        · exact hm_not_sq hle
        · exact hm_not_assoc I hmem hle
      obtain ⟨x, hx, hx2, hx_assoc⟩ := hex
      have hx_nzd : x ∈ nonZeroDivisors R := by
        by_contra hnzd
        have hx_mem : x ∈ (⋃ p ∈ associatedPrimes R R, (p : Set R)) := by
          rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors R]
          exact hnzd
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx_mem
        exact hx_assoc p hp hxp
      let I := Ideal.span ({x} : Set R)
      let R' := R ⧸ I
      have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
      have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
      let _ : Nontrivial R' := Ideal.Quotient.nontrivial_iff.mpr hI_ne
      let _ : IsLocalRing R' :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      let _ : IsNoetherianRing R' := Ideal.Quotient.isNoetherianRing I
      -- Step 1: `FiniteFreeRes R m (maximalIdeal R)`
      let qmk : R →ₗ[R] (R ⧸ maximalIdeal R) := (maximalIdeal R).mkQ
      have hqmk_surj : Function.Surjective qmk := Submodule.mkQ_surjective (maximalIdeal R)
      have hker_qmk : FiniteFreeRes R m (LinearMap.ker qmk) :=
        finiteFreeRes_ker_of_succ m (R ⧸ maximalIdeal R) R qmk hqmk_surj hsucc
      let ek : LinearMap.ker qmk ≃ₗ[R] maximalIdeal R :=
        LinearEquiv.ofEq (LinearMap.ker qmk) (maximalIdeal R) (Submodule.ker_mkQ (maximalIdeal R))
      have hm_res : FiniteFreeRes R m (maximalIdeal R) := finiteFreeRes_of_equiv ek hker_qmk
      -- Step 2: `FiniteFreeRes R' m (R' ⊗[R] maximalIdeal R)`
      have hm_reg : ∀ y : maximalIdeal R, x • y = 0 → y = 0 := fun y hy => by
        ext
        have hy' : x * y.1 = 0 := congrArg Subtype.val hy
        exact (mem_nonZeroDivisors_iff.mp hx_nzd).1 y.1 hy'
      have hm'_res : FiniteFreeRes R' m (R' ⊗[R] maximalIdeal R) :=
        finiteFreeRes_baseChange_quot hx_nzd m (maximalIdeal R) hm_reg hm_res
      -- Step 3: Kaplansky split + direct factor + IH -> `IsRegularLocalRing R'`
      obtain ⟨esplit⟩ := tensor_maximalIdeal_equiv_residue_prod_maximalIdeal R hx hx2
      have hprod_res : FiniteFreeRes R' m ((R' ⧸ maximalIdeal R') × maximalIdeal R') :=
        finiteFreeRes_of_equiv esplit hm'_res
      have hres' : FiniteFreeRes R' m (R' ⧸ maximalIdeal R') :=
        finiteFreeRes_of_prod_left m (R' ⧸ maximalIdeal R') (maximalIdeal R') hprod_res
      have hreg' : IsRegularLocalRing R' := ih R' hres'
      -- Step 4: Lift minimal generators of `maximalIdeal R'` and adjoin `x`.
      have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal R' :=
        IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      obtain ⟨s', hs'_card, hs'_span⟩ :=
        (IsNoetherian.noetherian (maximalIdeal R')).exists_span_finset_card_eq_spanFinrank
      let lift_elem : R' → R := fun y => Classical.choose (Ideal.Quotient.mk_surjective y)
      have hlift_spec : ∀ y : R', Ideal.Quotient.mk I (lift_elem y) = y :=
        fun y => Classical.choose_spec (Ideal.Quotient.mk_surjective y)
      have hlift_mem : ∀ y ∈ maximalIdeal R', lift_elem y ∈ maximalIdeal R := by
        intro y hy
        rw [← hm_map, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, hay⟩ := hy
        have hdiff : lift_elem y - a ∈ I :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hlift_spec y, hay, sub_self])
        simpa using Ideal.add_mem _ (hI_le hdiff) ha
      let s : Finset R := insert x (s'.image lift_elem)
      have hm_eq_span : maximalIdeal R = Ideal.span (s : Set R) := by
        apply le_antisymm
        · intro a ha
          have ha' : Ideal.Quotient.mk I a ∈ maximalIdeal R' := by
            rw [← hm_map]
            exact Ideal.mem_map_of_mem _ ha
          have ha'_span : Ideal.Quotient.mk I a ∈ Ideal.span (s' : Set R') := by
            simpa [hs'_span] using ha'
          have ha_img : Ideal.Quotient.mk I a ∈
              (Ideal.span (s : Set R)).map (Ideal.Quotient.mk I) := by
            have hle_img : Ideal.span (s' : Set R') ≤
                (Ideal.span (s : Set R)).map (Ideal.Quotient.mk I) := by
              rw [Ideal.span_le]
              intro y hy
              rw [SetLike.mem_coe, ← hlift_spec y]
              exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))))
            exact hle_img ha'_span
          rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective] at ha_img
          obtain ⟨b, hb_span, hba⟩ := ha_img
          have hsub_I : a - b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hba, sub_self])
          have hsub_span : a - b ∈ Ideal.span (s : Set R) := by
            refine Ideal.span_le.mpr ?_ hsub_I
            intro z hz
            rw [Set.mem_singleton_iff.mp hz]
            exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          simpa using Ideal.add_mem _ hsub_span hb_span
        · rw [Ideal.span_le]
          intro z hz
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
          · exact hx
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
            have hy_mem : y ∈ maximalIdeal R' := hs'_span ▸ Submodule.subset_span hy
            exact hlift_mem y hy_mem
      have hsf_le : (maximalIdeal R).spanFinrank ≤ (maximalIdeal R').spanFinrank + 1 := by
        rw [hm_eq_span]
        calc (Ideal.span (s : Set R)).spanFinrank
            ≤ (s : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet
          _ = s.card := Set.ncard_coe_finset s
          _ ≤ (s'.image lift_elem).card + 1 := Finset.card_insert_le _ _
          _ ≤ s'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = (maximalIdeal R').spanFinrank + 1 := by rw [hs'_card]
      have hkrull_le : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim R := by
        have h1 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
            ((maximalIdeal R').spanFinrank : WithBot ℕ∞) + 1 := by exact_mod_cast hsf_le
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := R'),
          ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx_nzd hx] at h1
        exact h1
      exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R hkrull_le

/-- Identification `LocalizedModule p.primeCompl (S ⧸ p) ≃ₗ[S_p] (S_p ⧸ maximalIdeal S_p)`. -/
noncomputable def localizedQuotientEquivMaximalIdeal (S : Type) [CommRing S]
    (p : Ideal S) [p.IsPrime] :
    LocalizedModule p.primeCompl (S ⧸ p) ≃ₗ[Localization.AtPrime p]
      (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p)) := by
  let A := Localization.AtPrime p
  let e₀ : LocalizedModule p.primeCompl (S ⧸ p) ≃ₗ[A]
      (LocalizedModule p.primeCompl S ⧸ (p : Submodule S S).localized p.primeCompl) :=
    (localizedQuotientEquiv (p := p.primeCompl) (M := S) (M' := p)).symm
  let _ : IsLocalizedModule p.primeCompl (Algebra.linearMap S A) :=
    (isLocalizedModule_iff_isLocalization' p.primeCompl A).mpr inferInstance
  let e₁ : LocalizedModule p.primeCompl S ≃ₗ[A] A :=
    (IsLocalizedModule.linearEquiv p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl S)
      (Algebra.linearMap S A)).extendScalarsOfIsLocalization p.primeCompl A
  have hmap : Submodule.map e₁.toLinearMap ((p : Submodule S S).localized p.primeCompl) =
      maximalIdeal A := by
    rw [Submodule.localized, Submodule.localized'_eq_span, Submodule.map_span,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    change Ideal.span (e₁ '' (LocalizedModule.mkLinearMap p.primeCompl S '' (p : Set S))) =
      Ideal.span (algebraMap S A '' (p : Set S))
    congr 1
    ext y
    simp only [Set.mem_image]
    have heq (m : S) : e₁ (LocalizedModule.mkLinearMap p.primeCompl S m) = algebraMap S A m := by
      simpa [e₁] using IsLocalizedModule.linearEquiv_apply p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl S) (Algebra.linearMap S A) m
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨m, hm, (heq m).symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨LocalizedModule.mkLinearMap p.primeCompl S m, ⟨m, hm, rfl⟩, heq m⟩
  exact e₀.trans (Submodule.Quotient.equiv _ (maximalIdeal A) e₁ hmap)

/-- If `S ⧸ p` has a finite free resolution over a Noetherian ring `S`, then `Localization.AtPrime p`
is a regular local ring. -/
theorem isRegularLocalRing_localization_atPrime_of_finiteFreeRes (S : Type) [CommRing S]
    [IsNoetherianRing S] (p : Ideal S) [p.IsPrime] {n : ℕ}
    (h : FiniteFreeRes S n (S ⧸ p)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let A := Localization.AtPrime p
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have hloc : FiniteFreeRes A n (LocalizedModule p.primeCompl (S ⧸ p)) :=
    finiteFreeRes_localizedModule S p.primeCompl h
  have hres : FiniteFreeRes A n (A ⧸ maximalIdeal A) :=
    finiteFreeRes_of_equiv (localizedQuotientEquivMaximalIdeal S p) hloc
  exact isRegularLocalRing_of_finiteFreeRes_residue n A hres

#print axioms isRegularLocalRing_of_finiteFreeRes_residue
#print axioms finiteFreeRes_of_baseChange_quot
#print axioms isRegularLocalRing_localization_atPrime_of_finiteFreeRes

end SerreHandoff
