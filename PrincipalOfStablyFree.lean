import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible

theorem principal_of_stablyFree_invertible_ideal {A : Type*} [CommRing A]
    (I : Ideal A) [Module.IsStablyFree A I] [Module.Invertible A I] : I.IsPrincipal := by
  letI := Module.free_of_isStablyFree_of_invertible A I
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := A) (M := I)).mp inferInstance
  let g : I := e.symm 1
  refine ⟨(g : A), le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr g.property))⟩
  intro a ha
  let z : I := ⟨a, ha⟩
  have h : e z • g = z := by apply e.injective; simp [g]
  rw [← show (e z • g : I).val = a from congrArg Subtype.val h]
  exact (Ideal.span {(g : A)}).smul_mem (e z) (Ideal.subset_span rfl)

#print axioms principal_of_stablyFree_invertible_ideal
