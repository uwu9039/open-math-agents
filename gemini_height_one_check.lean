import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Nakayama

open IsLocalRing

/-!
Gemini Round 2 independent verification file for `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg`:
direct proof that height-1 primes (and all non-maximal primes) are principal in regular local rings
of dimension `d ≤ 2`, without using UFD, Koszul complexes, `Tor`, or completion.
-/

-- 1. `d ≤ 1` via Mathlib's `tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain` (5 → 0).
theorem isPrincipalIdealRing_of_spanFinrank_le_one
    (S : Type*) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (hd : (maximalIdeal S).spanFinrank ≤ 1) :
    IsPrincipalIdealRing S := by
  have hfin : Module.finrank (ResidueField S) (CotangentSpace S) = (maximalIdeal S).spanFinrank := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)] at h1
    exact_mod_cast h1
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 5 0).mp (hfin.le.trans hd)

-- 2. `d = 2` elementary direct proof via quotient by a parameter `x ∈ m \ (m² ∪ P)` and Nakayama.
theorem isPrincipal_of_isPrime_ne_maximalIdeal_of_spanFinrank_eq_two
    (S : Type*) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (hd : (maximalIdeal S).spanFinrank = 2)
    (P : Ideal S) [P.IsPrime] (hP_ne : P ≠ maximalIdeal S)
    (hquot : ∀ (x : S) (hx : x ∈ maximalIdeal S), x ∉ maximalIdeal S ^ 2 →
      let I := Ideal.span ({x} : Set S)
      let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h => (maximalIdeal.isMaximal S).ne_top
          (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
      let _ : IsLocalRing (S ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      IsRegularLocalRing (S ⧸ I) ∧ (maximalIdeal (S ⧸ I)).spanFinrank = 1 ∧ IsDomain (S ⧸ I)) :
    P.IsPrincipal := by
  -- Step A: `maximalIdeal S` is not contained in `(maximalIdeal S)^2` (Nakayama).
  have hm_not_sq : ¬ (maximalIdeal S ≤ maximalIdeal S ^ 2) := by
    intro hle
    have hm_bot : maximalIdeal S = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) (maximalIdeal S)
        (IsNoetherian.noetherian _)
        (by simpa [smul_eq_mul, pow_two] using hle)
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).ge
    have h0 : (maximalIdeal S).spanFinrank = 0 := by simp [hm_bot]
    omega
  -- Step B: `maximalIdeal S` is not contained in `P`.
  have hm_not_P : ¬ (maximalIdeal S ≤ P) := fun hle =>
    hP_ne (le_antisymm (IsLocalRing.le_maximalIdeal ‹P.IsPrime›.ne_top) hle)
  -- Step C: elementary 2-subgroup avoidance gives `x ∈ m \ (m² ∪ P)`.
  have hex : ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S ^ 2 ∧ x ∉ P := by
    obtain ⟨a, ha_m, ha_sq⟩ := SetLike.not_le_iff_exists.mp hm_not_sq
    obtain ⟨b, hb_m, hb_P⟩ := SetLike.not_le_iff_exists.mp hm_not_P
    by_cases ha_P : a ∈ P
    · by_cases hb_sq : b ∈ maximalIdeal S ^ 2
      · refine ⟨a + b, (maximalIdeal S).add_mem ha_m hb_m, ?_, ?_⟩
        · intro hab
          have : a = (a + b) - b := by ring
          rw [this] at ha_sq
          exact ha_sq ((maximalIdeal S ^ 2).sub_mem hab hb_sq)
        · intro hab
          have : b = (a + b) - a := by ring
          rw [this] at hb_P
          exact hb_P (P.sub_mem hab ha_P)
      · exact ⟨b, hb_m, hb_sq, hb_P⟩
    · exact ⟨a, ha_m, ha_sq, ha_P⟩
  obtain ⟨x, hx_m, hx_sq, hx_P⟩ := hex
  let I := Ideal.span ({x} : Set S)
  have hI_le : I ≤ maximalIdeal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_m)
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ hI_le))
  let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let _ : IsLocalRing (S ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨hreg_q, hdim_q, hdom_q⟩ := hquot x hx_m hx_sq
  have hpir_q : IsPrincipalIdealRing (S ⧸ I) :=
    isPrincipalIdealRing_of_spanFinrank_le_one (S ⧸ I) (by convert hdim_q.le)
  -- Step D: image of `P` in the PID `S ⧸ I` is principal; lift generator `y ∈ P`.
  let π := Ideal.Quotient.mk I
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal (P.map π)).principal
  have hz_mem : z ∈ P.map π := by rw [hz]; exact Ideal.subset_span rfl
  obtain ⟨y, hy_P, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hz_mem
  -- Step E: `P ≤ span {y} ⊔ m • P`.
  have hP_le : P ≤ Ideal.span ({y} : Set S) ⊔ maximalIdeal S • P := by
    intro a ha_P
    have hπa : π a ∈ Ideal.span ({π y} : Set (S ⧸ I)) := by
      have hmem : π a ∈ P.map π := Ideal.mem_map_of_mem π ha_P
      rw [hz] at hmem
      exact hmem
    rw [Ideal.mem_span_singleton] at hπa
    obtain ⟨r', hr'⟩ := hπa
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    have hsub_ker : a - y * r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hr', sub_self]
    rw [Ideal.mem_span_singleton] at hsub_ker
    obtain ⟨s, hs⟩ := hsub_ker
    have hxs_P : x * s ∈ P := by
      rw [← hs]
      exact P.sub_mem ha_P (P.mul_mem_right r hy_P)
    have hs_P : s ∈ P := (‹P.IsPrime›.mem_or_mem hxs_P).resolve_left hx_P
    have ha_eq : a = y * r + x * s := by rw [← hs]; ring
    rw [ha_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
    · simpa [smul_eq_mul] using Submodule.smul_mem_smul hx_m hs_P
  -- Step F: Nakayama gives `P ≤ span {y}`, hence `P = span {y}`.
  have hP_le_y : P ≤ Ideal.span ({y} : Set S) :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian P)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).ge
      hP_le
  exact ⟨y, le_antisymm hP_le_y ((Ideal.span_singleton_le_iff_mem P).mpr hy_P)⟩

-- 3. Combine `d ≤ 2` for height-1 primes and deduce `UniqueFactorizationMonoid S`.
theorem isPrincipal_of_height_eq_one_of_spanFinrank_le_two
    (S : Type*) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (hd : (maximalIdeal S).spanFinrank ≤ 2)
    (P : Ideal S) [P.IsPrime] (hht : P.height = 1)
    (hquot : ∀ (x : S) (hx : x ∈ maximalIdeal S), x ∉ maximalIdeal S ^ 2 →
      let I := Ideal.span ({x} : Set S)
      let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h => (maximalIdeal.isMaximal S).ne_top
          (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
      let _ : IsLocalRing (S ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      IsRegularLocalRing (S ⧸ I) ∧ (maximalIdeal (S ⧸ I)).spanFinrank = 1 ∧ IsDomain (S ⧸ I)) :
    P.IsPrincipal := by
  rcases Nat.lt_or_eq_of_le hd with hlt | heq
  · have : IsPrincipalIdealRing S := isPrincipalIdealRing_of_spanFinrank_le_one S (by omega)
    exact IsPrincipalIdealRing.principal P
  · have hP_ne : P ≠ maximalIdeal S := by
      intro hpm
      have hm_ht : (maximalIdeal S).height = (2 : ℕ∞) := by
        have h1 : ((maximalIdeal S).height : WithBot ℕ∞) = ((maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
          rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
            IsRegularLocalRing.spanFinrank_maximalIdeal]
        rw [heq] at h1
        exact WithBot.coe_injective h1
      rw [hpm, hm_ht] at hht
      exact absurd hht (by decide)
    exact isPrincipal_of_isPrime_ne_maximalIdeal_of_spanFinrank_eq_two S heq P hP_ne hquot

theorem uniqueFactorizationMonoid_of_spanFinrank_le_two
    (S : Type*) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (hd : (maximalIdeal S).spanFinrank ≤ 2)
    (hquot : ∀ (x : S) (hx : x ∈ maximalIdeal S), x ∉ maximalIdeal S ^ 2 →
      let I := Ideal.span ({x} : Set S)
      let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h => (maximalIdeal.isMaximal S).ne_top
          (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
      let _ : IsLocalRing (S ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      IsRegularLocalRing (S ⧸ I) ∧ (maximalIdeal (S ⧸ I)).spanFinrank = 1 ∧ IsDomain (S ⧸ I)) :
    UniqueFactorizationMonoid S :=
  UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    (fun P _ hht => isPrincipal_of_height_eq_one_of_spanFinrank_le_two S hd P hht hquot)

theorem three_le_spanFinrank_of_nonprincipal_ne_maximalIdeal
    (S : Type*) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (P : Ideal S) [P.IsPrime] (hP : ¬ P.IsPrincipal) (hP_ne : P ≠ maximalIdeal S)
    (hquot : ∀ (x : S) (hx : x ∈ maximalIdeal S), x ∉ maximalIdeal S ^ 2 →
      let I := Ideal.span ({x} : Set S)
      let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h => (maximalIdeal.isMaximal S).ne_top
          (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
      let _ : IsLocalRing (S ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      IsRegularLocalRing (S ⧸ I) ∧ (maximalIdeal (S ⧸ I)).spanFinrank = 1 ∧ IsDomain (S ⧸ I)) :
    3 ≤ (maximalIdeal S).spanFinrank := by
  by_contra! hlt
  have hle : (maximalIdeal S).spanFinrank ≤ 2 := by omega
  rcases Nat.lt_or_eq_of_le hle with h1 | h2
  · have : IsPrincipalIdealRing S := isPrincipalIdealRing_of_spanFinrank_le_one S (by omega)
    exact hP (IsPrincipalIdealRing.principal P)
  · exact hP (isPrincipal_of_isPrime_ne_maximalIdeal_of_spanFinrank_eq_two S h2 P hP_ne hquot)

#print axioms isPrincipalIdealRing_of_spanFinrank_le_one
#print axioms isPrincipal_of_isPrime_ne_maximalIdeal_of_spanFinrank_eq_two
#print axioms isPrincipal_of_height_eq_one_of_spanFinrank_le_two
#print axioms uniqueFactorizationMonoid_of_spanFinrank_le_two
#print axioms three_le_spanFinrank_of_nonprincipal_ne_maximalIdeal
