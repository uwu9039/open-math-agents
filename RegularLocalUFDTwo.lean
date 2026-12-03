import Mathlib
-- Parameter and domain lemmas from the project reduction, credited to @avatarneil and @ppleskov.
open IsLocalRing Module Ideal CategoryTheory Limits MonoidalCategory TensorProduct Function Classical
lemma isRegularLocalRing_quotient_span_singleton
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let I := Ideal.span ({x} : Set R)
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (fun h => (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    IsRegularLocalRing (R ⧸ I) ∧ (maximalIdeal (R ⧸ I)).spanFinrank = n := by
  classical
  intro I _ _
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hkrull_R : ringKrullDim R = (n + 1 : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim]
  have hspan_le_n : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n := by
    let k := ResidueField R
    have hfinrank : Module.finrank k (CotangentSpace R) = n + 1 := by
      have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
      rw [hkrull_R] at h1
      exact_mod_cast h1
    let v : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
    have hv : v ≠ 0 := by
      intro h0
      rw [Ideal.toCotangent_eq_zero] at h0
      exact hx2 (by simpa [pow_two] using h0)
    let L : Submodule k (CotangentSpace R) := Submodule.span k {v}
    have hL_rank : Module.finrank k L = 1 := finrank_span_singleton hv
    let Q := CotangentSpace R ⧸ L
    have hQ_rank : Module.finrank k Q = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      dsimp only [Q]
      omega
    let b := Module.finBasisOfFinrankEq k Q hQ_rank
    have hlift (i : Fin n) : ∃ y : maximalIdeal R,
        L.mkQ ((maximalIdeal R).toCotangent y) = b i := by
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective L (b i)
      obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective (maximalIdeal R) w
      exact ⟨y, by rw [hy, hw]⟩
    choose y hy using hlift
    let yf : Fin n → R := fun i => (y i : R)
    let s : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range y)
    have hspan_cot : Submodule.span k ((maximalIdeal R).toCotangent '' s) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hbw : L.mkQ w ∈ Submodule.span k (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hbw
      obtain ⟨c, hc⟩ := hbw
      have hdiff : w - ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) ∈ L := by
        rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, map_sum]
        simp_rw [map_smul, hy]
        rw [hc, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff
      obtain ⟨a, ha⟩ := hdiff
      have hw_eq : w = a • v + ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) := by
        rw [ha]; abel
      rw [hw_eq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨x, hx⟩, Set.mem_insert _ _, rfl⟩)
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
          (Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
    have hspan_top : Submodule.span R s = ⊤ :=
      (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
    have hm_eq : maximalIdeal R = Ideal.span (insert x (Set.range yf)) := by
      have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspan_top
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
      convert hmap.symm using 2
      ext z
      simp [s, yf, eq_comm]
    have hmq_eq : maximalIdeal (R ⧸ I) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) := by
      rw [← hm_map, hm_eq, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | ⟨i, rfl⟩
        · have hx0 : Ideal.Quotient.mk I z = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [hx0]
          exact Submodule.zero_mem _
        · exact Ideal.subset_span ⟨i, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨yf i, Or.inr ⟨i, rfl⟩, rfl⟩
    rw [hmq_eq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ n := by
          have h1 : (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) =
              ((Finset.univ.image (fun i : Fin n => Ideal.Quotient.mk I (yf i))) : Set (R ⧸ I)) := by
            ext z; simp
          rw [h1, Set.ncard_coe_finset]
          exact Finset.card_image_le.trans (by simp)
  have hI_sf : I.spanFinrank ≤ 1 := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
  have hI_jac : I ≤ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun m hm => (IsLocalRing.eq_maximalIdeal hm).symm ▸ hI_le
  have hkd := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I hI_jac
  have hkd_ge : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    rw [hkrull_R] at hkd
    have h1 : (I.spanFinrank : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hI_sf
    have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) + 1 :=
      hkd.trans (add_le_add le_rfl h1)
    cases hd : ringKrullDim (R ⧸ I) with
    | bot =>
      rw [hd] at h2
      simp at h2
    | coe a =>
      rw [hd] at h2
      have h2' : ((n + 1 : ℕ) : ℕ∞) ≤ a + 1 := WithBot.coe_le_coe.mp h2
      have ha : (n : ℕ∞) ≤ a := by
        cases a with
        | top => exact le_top
        | coe m =>
          norm_cast at h2' ⊢
          omega
      exact WithBot.coe_le_coe.mpr ha
  have hreg : IsRegularLocalRing (R ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I)
      ((Nat.cast_le.mpr hspan_le_n).trans hkd_ge)
  have hkd_le : ringKrullDim (R ⧸ I) ≤ (n : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact_mod_cast hspan_le_n
  have heq : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact le_antisymm hkd_le hkd_ge
  exact ⟨hreg, by exact_mod_cast heq⟩

lemma maximalIdeal_not_le_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1) :
    ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
  intro hle
  have hm_bot : maximalIdeal R = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
      (IsNoetherian.noetherian _)
      (by simpa [smul_eq_mul, pow_two] using hle)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
  have h0 : (maximalIdeal R).spanFinrank = 0 := by simp [hm_bot]
  omega

/-- Every regular local ring is an integral domain. -/
theorem isDomain_of_isRegularLocalRing_aux (d : ℕ) :
    ∀ (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ _ h0
    have hm_bot : maximalIdeal R = ⊥ := by
      have h1 : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
        have h2 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), h0] at h2
        exact_mod_cast h2
      have hsub : Subsingleton (CotangentSpace R) :=
        Module.finrank_zero_iff.mp h1
      have hfield : IsField R := subsingleton_cotangentSpace_iff.mp hsub
      exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield
    let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot).toField
    infer_instance
  | succ n ih =>
    intro R _ _ hdim
    have hm_ne_sq := maximalIdeal_not_le_sq hdim
    have hm_not_min (p : Ideal R) (hp : p ∈ minimalPrimes R) : ¬ (maximalIdeal R ≤ p) := by
      intro hle
      have hp_prime : p.IsPrime := hp.1.1
      have hp_eq : p = maximalIdeal R :=
        le_antisymm (IsLocalRing.le_maximalIdeal hp_prime.ne_top) hle
      have hkd0 : Ring.KrullDimLE 0 R := by
        rw [Ring.krullDimLE_zero_iff]
        intro q hq
        have hqp : q ≤ p := hp_eq ▸ IsLocalRing.le_maximalIdeal hq.ne_top
        have heq : q = p := le_antisymm hqp (hp.2 ⟨hq, bot_le⟩ hqp)
        rw [heq, hp_eq]
        exact maximalIdeal.isMaximal R
      have hle0 : ringKrullDim R ≤ 0 := Ring.krullDimLE_iff.mp hkd0
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim] at hle0
      have : (n + 1 : ℕ) ≤ 0 := by exact_mod_cast hle0
      omega
    have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hex : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
      by_contra! hall
      have hsub' : (maximalIdeal R : Set R) ⊆
          ⋃ I ∈ insert (maximalIdeal R ^ 2) (minimalPrimes R), (I : Set R) := by
        intro x hx
        by_cases hx2 : x ∈ maximalIdeal R ^ 2
        · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
        · obtain ⟨p, hp, hxp⟩ := hall x hx hx2
          exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
      have havoid := Ideal.subset_union_prime_finite (I := maximalIdeal R)
        (hfin.insert (maximalIdeal R ^ 2))
        (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
        (fun I hI hne1 _ => by
          rcases Set.mem_insert_iff.mp hI with rfl | hmin
          · exact (hne1 rfl).elim
          · exact hmin.1.1)
      obtain ⟨I, hI, hle⟩ := havoid.mp hsub'
      rcases Set.mem_insert_iff.mp hI with rfl | hmin
      · exact hm_ne_sq hle
      · exact hm_not_min I hmin hle
    obtain ⟨x, hx, hx2, hx_min⟩ := hex
    let I := Ideal.span ({x} : Set R)
    have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨hreg_q, hdim_q⟩ := isRegularLocalRing_quotient_span_singleton hdim hx hx2
    have hdom_q : IsDomain (R ⧸ I) := ih (R ⧸ I) hdim_q
    have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdom_q
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := I) bot_le
    have hp_prime : p.IsPrime := hp_min.1.1
    have hp_le_mul : p ≤ maximalIdeal R • p := by
      intro y hy
      have hyI : y ∈ I := hp_le hy
      rw [Ideal.mem_span_singleton] at hyI
      obtain ⟨r, rfl⟩ := hyI
      have hr : r ∈ p := (hp_prime.mem_or_mem hy).resolve_left (hx_min p hp_min)
      simpa [smul_eq_mul] using Submodule.smul_mem_smul hx hr
    have hp_bot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        (IsNoetherian.noetherian p)
        hp_le_mul
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
    have hbot_prime : (⊥ : Ideal R).IsPrime := hp_bot ▸ hp_prime
    let _ : NoZeroDivisors R := ⟨fun {a b} hab => by
      have hmem : a * b ∈ (⊥ : Ideal R) := by simpa using hab
      rcases hbot_prime.mem_or_mem hmem with ha | hb
      · exact Or.inl (by simpa using ha)
      · exact Or.inr (by simpa using hb)⟩
    exact NoZeroDivisors.to_isDomain R

theorem isDomain_of_isRegularLocalRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl
-- Low-dimensional ideal arguments by Gemini (gemini_height_one_check.lean).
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

theorem regularLocal_ufd_le_two (S : Type*) [CommRing S] [IsRegularLocalRing S]
    (hd : (maximalIdeal S).spanFinrank ≤ 2) : UniqueFactorizationMonoid S := by
  letI := isDomain_of_isRegularLocalRing S
  by_cases h : (maximalIdeal S).spanFinrank ≤ 1
  · letI := isPrincipalIdealRing_of_spanFinrank_le_one S h
    infer_instance
  · have he : (maximalIdeal S).spanFinrank = 1 + 1 := by omega
    apply uniqueFactorizationMonoid_of_spanFinrank_le_two S hd
    intro x hx hx2 I hn hl
    obtain ⟨hr, hdim⟩ := isRegularLocalRing_quotient_span_singleton he hx hx2
    letI : IsRegularLocalRing (S ⧸ I) := hr
    exact ⟨hr, hdim, isDomain_of_isRegularLocalRing _⟩

#print axioms regularLocal_ufd_le_two
#check Module.free_of_isStablyFree_of_invertible
