import SerreRegularity
import ThreeDimAssembly
import gemini_dim_check
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Free

open IsLocalRing Module Ideal TensorProduct Function

namespace SerreHandoff

-- Parameter and domain lemmas adapted from `RegularLocalUFDTwo.lean`
-- (originally credited to `@avatarneil` and `@ppleskov` in the project reduction).

/-- Quotienting a regular local ring of dimension `n + 1` by an element `x ∈ m \ m²` gives a
regular local ring of dimension `n`. -/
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

lemma maximalIdeal_eq_bot_of_spanFinrank_eq_zero {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (h0 : (maximalIdeal R).spanFinrank = 0) : maximalIdeal R = ⊥ := by
  have h1 : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
    have h2 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), h0] at h2
    exact_mod_cast h2
  have hsub : Subsingleton (CotangentSpace R) := Module.finrank_zero_iff.mp h1
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp (subsingleton_cotangentSpace_iff.mp hsub)

/-- Every regular local ring is an integral domain. -/
theorem isDomain_of_isRegularLocalRing_aux (d : ℕ) :
    ∀ (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R := by
  induction d with
  | zero =>
    intro R _ _ h0
    let _ : Field R :=
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
        (maximalIdeal_eq_bot_of_spanFinrank_eq_zero h0)).toField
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

/-- Pick a regular parameter `x ∈ maximalIdeal R \ maximalIdeal R ^ 2`, which is prime in `R`
and yields a regular local quotient `R ⧸ Ideal.span {x}` of dimension `n`. -/
theorem exists_param_prime_of_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1) :
    ∃ (x : R) (hx : x ∈ maximalIdeal R), x ∉ maximalIdeal R ^ 2 ∧ Prime x ∧
      let I := Ideal.span ({x} : Set R)
      let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (fun h => (maximalIdeal.isMaximal R).ne_top
          (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
      let _ : IsLocalRing (R ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      IsRegularLocalRing (R ⧸ I) ∧ (maximalIdeal (R ⧸ I)).spanFinrank = n := by
  have hm_not_sq := maximalIdeal_not_le_sq hdim
  obtain ⟨x, hx, hx2⟩ := SetLike.not_le_iff_exists.mp hm_not_sq
  have hx_ne : x ≠ 0 := fun h0 => hx2 (h0 ▸ Ideal.zero_mem _)
  let I := Ideal.span ({x} : Set R)
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
  let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let _ : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨hreg_q, hdim_q⟩ := isRegularLocalRing_quotient_span_singleton hdim hx hx2
  have hdom_q : IsDomain (R ⧸ I) := isDomain_of_isRegularLocalRing (R ⧸ I)
  have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdom_q
  have hx_prime : Prime x := (Ideal.span_singleton_prime hx_ne).mp hI_prime
  exact ⟨x, hx, hx2, hx_prime, hreg_q, hdim_q⟩

/-- **Hilbert's Syzygy Theorem** (finite free resolution version): every finitely generated module
over a regular local ring `R` has a finite free resolution of length `(maximalIdeal R).spanFinrank`. -/
theorem finiteFreeRes_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        FiniteFreeRes R d M := by
  intro d
  induction d with
  | zero =>
    intro R _ _ h0 M _ _ hfinM
    let _ : Field R :=
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
        (maximalIdeal_eq_bot_of_spanFinrank_eq_zero h0)).toField
    exact ⟨hfinM, inferInstance⟩
  | succ n ih =>
    intro R _ _ hdim M _ _ hfinM
    let _ : IsDomain R := isDomain_of_isRegularLocalRing R
    have hm_not_sq := maximalIdeal_not_le_sq hdim
    obtain ⟨x, hx, hx2⟩ := SetLike.not_le_iff_exists.mp hm_not_sq
    have hx_ne : x ≠ 0 := fun h0 => hx2 (h0 ▸ Ideal.zero_mem _)
    have hx_nzd : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr hx_ne
    let I := Ideal.span ({x} : Set R)
    let R' := R ⧸ I
    have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
    let _ : Nontrivial R' := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    let _ : IsLocalRing R' :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨hreg_q, hdim_q⟩ := isRegularLocalRing_quotient_span_singleton hdim hx hx2
    obtain ⟨r, f, hf⟩ := exists_finite_free_surj (R := R) M
    let F := Fin r → R
    let K := LinearMap.ker f
    let _ : IsNoetherian R F := isNoetherian_of_isNoetherianRing_of_finite R F
    let _ : Module.Finite R K := (Module.Finite.iff_fg (R := R)).mpr (IsNoetherian.noetherian K)
    have hregK : ∀ y : K, x • y = 0 → y = 0 := fun y hy => by
      ext i
      have hi : x * y.1 i = 0 := congrFun (congrArg Subtype.val hy) i
      exact (mul_eq_zero.mp hi).resolve_left hx_ne
    have hfin_q : Module.Finite R' (R' ⊗[R] K) := inferInstance
    have hres_q : FiniteFreeRes R' n (R' ⊗[R] K) := ih R' hdim_q (R' ⊗[R] K)
    have hK_res : FiniteFreeRes R n K := finiteFreeRes_of_baseChange_quot hx hx_nzd n K hregK hres_q
    exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, hK_res⟩

theorem finiteFreeRes_of_isRegularLocalRing
    (R : Type) [CommRing R] [IsRegularLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    FiniteFreeRes R (maximalIdeal R).spanFinrank M :=
  finiteFreeRes_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl M

lemma hasFiniteProjRes_of_finiteFreeRes {R : Type} [CommRing R] :
    ∀ {n : ℕ} {M : Type} [AddCommGroup M] [Module R M],
      FiniteFreeRes R n M → HasFiniteProjRes R n M
  | 0, _, _, _, ⟨hfin, _⟩ => ⟨hfin, inferInstance⟩
  | _ + 1, _, _, _, ⟨F, _, _, hfinF, _, f, hf, hK⟩ =>
      ⟨F, inferInstance, inferInstance, hfinF, inferInstance, f, hf,
        hasFiniteProjRes_of_finiteFreeRes hK⟩

/-- Localization of a regular local ring at any prime ideal is a regular local ring. -/
theorem regularLocal_isRegularLocal_localization_atPrime
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (p : Ideal S) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : Module.Finite S (S ⧸ p) :=
    Module.Finite.of_surjective (p.mkQ) (Submodule.mkQ_surjective p)
  exact isRegularLocalRing_localization_atPrime_of_finiteFreeRes S p
    (finiteFreeRes_of_isRegularLocalRing S (S ⧸ p))

/-- **Auslander–Buchsbaum Theorem**: every regular local ring is a unique factorization domain
(in arbitrary Krull dimension). -/
theorem regularLocal_ufd_aux :
    ∀ (d : ℕ) (S : Type) [CommRing S] [IsRegularLocalRing S],
      (maximalIdeal S).spanFinrank = d → UniqueFactorizationMonoid S := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S _ _ hdim
    cases d with
    | zero =>
      let _ : Field S :=
        (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
          (maximalIdeal_eq_bot_of_spanFinrank_eq_zero hdim)).toField
      infer_instance
    | succ n =>
      let _ : IsDomain S := isDomain_of_isRegularLocalRing S
      have hm_not_sq := maximalIdeal_not_le_sq hdim
      obtain ⟨x, hx, hx2⟩ := SetLike.not_le_iff_exists.mp hm_not_sq
      have hx_ne : x ≠ 0 := fun h0 => hx2 (h0 ▸ Ideal.zero_mem _)
      let I := Ideal.span ({x} : Set S)
      have hI_le : I ≤ maximalIdeal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
      have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ hI_le))
      let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
      let _ : IsLocalRing (S ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      obtain ⟨_, _⟩ := isRegularLocalRing_quotient_span_singleton hdim hx hx2
      have hdom_q : IsDomain (S ⧸ I) := isDomain_of_isRegularLocalRing (S ⧸ I)
      have hI_prime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdom_q
      have hx_prime : Prime x := (Ideal.span_singleton_prime hx_ne).mp hI_prime
      apply ufd_of_prime_and_finiteProjRes_and_local_ufd S hx_prime
      · intro P _ _
        have : Module.Finite S P :=
          (Module.Finite.iff_fg (R := S)).mpr (IsNoetherian.noetherian P)
        exact ⟨(maximalIdeal S).spanFinrank,
          hasFiniteProjRes_of_finiteFreeRes (finiteFreeRes_of_isRegularLocalRing S P)⟩
      · intro p hp hxp
        let _ : IsRegularLocalRing (Localization.AtPrime p) :=
          regularLocal_isRegularLocal_localization_atPrime S p
        have hp_lt : p < maximalIdeal S :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) (fun h => hxp (h ▸ hx))
        have hm_kd : ((maximalIdeal S).height : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
          have h1 := Ideal.height_le_ringKrullDim_of_isPrime (I := maximalIdeal S)
          rwa [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hdim] at h1
        have hm_fh : (maximalIdeal S).FiniteHeight := by
          rw [Ideal.finiteHeight_iff]
          right
          have hlt : ((maximalIdeal S).height : WithBot ℕ∞) < (⊤ : WithBot ℕ∞) :=
            lt_of_le_of_lt hm_kd (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (n + 1)))
          exact fun htop => by
            rw [htop] at hlt
            exact lt_irrefl _ hlt
        have hp_lt_m : p.height < (maximalIdeal S).height :=
          Ideal.height_strict_mono_of_isPrime_of_isPrime hp_lt
        have hloc_dim :
            ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) <
              ((n + 1 : ℕ) : WithBot ℕ∞) := by
          rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := Localization.AtPrime p),
            IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
          exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hp_lt_m) hm_kd
        have hloc_nat : (maximalIdeal (Localization.AtPrime p)).spanFinrank < n + 1 := by
          exact_mod_cast hloc_dim
        exact ih (maximalIdeal (Localization.AtPrime p)).spanFinrank hloc_nat
          (Localization.AtPrime p) rfl

theorem regularLocal_ufd (S : Type) [CommRing S] [IsRegularLocalRing S] :
    UniqueFactorizationMonoid S :=
  regularLocal_ufd_aux (maximalIdeal S).spanFinrank S rfl

/-- Unconditional lower bound `4 ≤ dim S` for the complementary-dimension `H2` branch
(`OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1.H2`). -/
theorem four_le_dim_of_H2_hypotheses
    (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hP : ¬ P.IsPrincipal) (hQ : ¬ Q.IsPrincipal)
    (hdim : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S) :
    4 ≤ (maximalIdeal S).spanFinrank ∧ (4 : WithBot ℕ∞) ≤ ringKrullDim S := by
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  let _ : UniqueFactorizationMonoid S := regularLocal_ufd S
  exact dim_ge_four_of_ufd S P Q hP hQ hdim

#print axioms finiteFreeRes_of_isRegularLocalRing
#print axioms regularLocal_isRegularLocal_localization_atPrime
#print axioms regularLocal_ufd
#print axioms four_le_dim_of_H2_hypotheses

end SerreHandoff
