import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Noetherian.Basic

namespace SerreHandoff

/-- Finite free resolutions, presented by successive surjections onto syzygies. -/
def FiniteFreeRes (A : Type) [CommRing A] :
    ℕ → ∀ (M : Type) [AddCommGroup M] [Module A M], Prop
  | 0, M, _, _ => Module.Finite A M ∧ Module.Free A M
  | n+1, M, _, _ => ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F),
      Module.Finite A F ∧ Module.Free A F ∧
      ∃ f : F →ₗ[A] M, Function.Surjective f ∧ FiniteFreeRes A n (LinearMap.ker f)

theorem stablyFree_of_finiteFreeRes (A : Type) [CommRing A] [IsNoetherianRing A]
    (n : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Projective A M]
    (hr : FiniteFreeRes A n M) : Module.IsStablyFree A M := by
  induction n generalizing M with
  | zero =>
    obtain ⟨_, hfree⟩ := hr
    exact @inferInstance _ (by letI := hfree; infer_instance)
  | succ n ih =>
    obtain ⟨F, _, _, _, _, f, hf, hk⟩ := hr
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
    let K := LinearMap.ker f
    let e : F ≃ₗ[A] K × M :=
      ((LinearMap.exact_subtype_ker_map f).splitSurjectiveEquiv (LinearMap.ker f).subtype_injective ⟨s, hs⟩).1
    letI : Module.Projective A K := Module.Projective.of_split
      (e.symm.toLinearMap.comp (LinearMap.inl A K M))
      ((LinearMap.fst A K M).comp e.toLinearMap) (by ext k; simp)
    have := ih K hk
    obtain ⟨T, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod A K
    let swap := e.trans (LinearEquiv.prodComm A K M)
    let equiv := (swap.prodCongr (LinearEquiv.refl A T)).trans (LinearEquiv.prodAssoc A M K T)
    have := Module.Free.of_equiv equiv
    exact Module.IsStablyFree.of_free_prod A M (K × T)

#print axioms stablyFree_of_finiteFreeRes
end SerreHandoff
