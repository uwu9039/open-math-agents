import UnramifiedVanishing

open IsLocalRing Module Ideal TensorProduct Function OMA.H2Proof
  OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1

namespace SerreHandoff

/-- The remaining ramified branch, with no common regular parameter. -/
def RamifiedResidual : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 →
    (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
    P ⊓ Q ≤ maximalIdeal S ^ 2 →
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem vanishing_of_common_parameter (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (h : ¬ P ⊓ Q ≤ maximalIdeal S ^ 2) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  have hPQ : (P ⊔ Q).radical = maximalIdeal S := by
    refine le_antisymm ?_ ?_
    · rw [← (maximalIdeal.isMaximal S).isPrime.radical]
      exact Ideal.radical_mono (sup_le (le_maximalIdeal ‹P.IsPrime›.ne_top)
        (le_maximalIdeal ‹Q.IsPrime›.ne_top))
    · rw [Ideal.radical_eq_sInf, le_sInf_iff]
      intro r ⟨hPQr, hrPrime⟩
      let rp : PrimeSpectrum S := ⟨r, hrPrime⟩
      have _ : Module.Finite S (S ⧸ P) :=
        Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
      have _ : Module.Finite S (S ⧸ Q) :=
        Module.Finite.of_surjective (Submodule.mkQ Q) (Submodule.mkQ_surjective Q)
      have hrP : rp ∈ Module.support S (S ⧸ P) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact le_sup_left.trans hPQr
      have hrQ : rp ∈ Module.support S (S ⧸ Q) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact le_sup_right.trans hPQr
      have hrPQ : rp ∈ Module.support S ((S ⧸ P) ⊗[S] (S ⧸ Q)) :=
        mem_support_tensorProduct_of_mem hrP hrQ
      have hr_eq : rp = closedPoint S :=
        support_subset_closedPoint_of_isFiniteLength hfin hrPQ
      exact (congrArg PrimeSpectrum.asIdeal hr_eq).ge
  obtain ⟨x, hx, hx2⟩ := Set.not_subset.mp h
  have hxP : x ∈ P := hx.1
  have hxQ : x ∈ Q := hx.2
  have hxm := le_maximalIdeal ‹P.IsPrime›.ne_top hxP
  have hx0 : x ≠ 0 := fun he => hx2 (he ▸ Ideal.zero_mem _)
  cases hd : (maximalIdeal S).spanFinrank with
  | zero =>
    have hm := (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hd
    exact False.elim (hx0 (by simpa [hm] using hxm))
  | succ n =>
    have hreg := SerreH4Proof.isRegularLocalRing_quotient_span_singleton hd hxm hx2
    exact SerreH4Proof.serre_h4_main S x hxm hx0 hreg.1 P Q hxP hxQ hPQ

theorem vanishing_iff_ramifiedResidual :
    (∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
      (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0) ↔ RamifiedResidual := by
  constructor
  · intro h S _ _ _ _ _ P Q _ _ hf hd _
    exact h S P Q hf hd
  · intro h S _ _ _ P Q _ _ hf hd
    by_cases he : (ringChar (ResidueField S) : S) = 0
    · exact nonramified_complete_regularLocal_vanishing S (.inl he) P Q hf hd
    by_cases hp : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
    · by_cases hc : P ⊓ Q ≤ maximalIdeal S ^ 2
      · exact h S he hp P Q hf hd hc
      · exact vanishing_of_common_parameter S P Q hf hc
    · exact nonramified_complete_regularLocal_vanishing S (.inr hp) P Q hf hd

#print axioms vanishing_iff_ramifiedResidual
end SerreHandoff
