import EquicharDiagonalBase

/-!
# Equicharacteristic Vanishing Branch for `R1.H3.R1.H2`

This file machine-checks the complete equicharacteristic branch of
`OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2`
(`Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0` under strict dimension inequality
`ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S`), building on the verified
diagonal-reduction and Koszul machinery in `EquicharDiagonalBase`:

1. `equichar_vanishing_of_diagDim_le` (Stage 1): assuming the diagonal quotient bound
   `ringKrullDim A ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)` for `R = z0 k n`,
   strict dimension inequality forces `supportDim A A < n = Δ_A.length`, so Koszul Euler
   characteristic vanishing (`z123.2.1`) and Tor-to-Koszul transfer (`z147`) yield
   `Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0`.
2. `equichar_diagDim_le` (Stage 2): choosing systems of parameters `u` of length `dim (R ⧸ P)` and
   `v` of length `dim (R ⧸ Q)` and mapping them via `i₁` and `i₂` into the diagonal ring `A`
   yields `r + s` elements generating an `maximalIdeal A`-primary ideal, whence
   `ringKrullDim A ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)` (and equality `equichar_diagDim_eq`
   by `z54.1`).
3. `equichar_powerSeries_vanishing` and `equichar_complete_regularLocal_vanishing` (Stage 3):
   unconditional equicharacteristic vanishing first for `z0 k n` and then, via Cohen's
   structure theorem (`z226`) and isomorphism transport (`z229`), for every complete
   equicharacteristic regular local ring `S`.
-/

open IsLocalRing Module Ideal TensorProduct Function OMA.H2Proof
  OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1

namespace SerreHandoff

/-- Flatness of iterated power series extension `z0 k m →+* z0 D m` induced by a homomorphism out
of a field `k` into a Noetherian local ring `D`. -/
lemma flat_z0_of_field {k D : Type} [Field k]
    [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (f : k →+* D) :
    ∀ m : ℕ,
      letI : Algebra (z0 k m) (z0 D m) := (z15 f m).toAlgebra
      Module.Flat (z0 k m) (z0 D m) := by
  have hf_loc : ∀ c ∈ maximalIdeal k, f c ∈ maximalIdeal D := by
    intro c hc
    rw [maximalIdeal_eq_bot (R := k), Ideal.mem_bot] at hc
    subst hc
    rw [map_zero]
    exact (maximalIdeal D).zero_mem
  intro m
  induction m with
  | zero =>
    dsimp only [z0, z15]
    let _ : Algebra k D := f.toAlgebra
    infer_instance
  | succ m ih =>
    exact z76 (z15 f m) (fun a ha => z23 hf_loc m ha) ih

/-- **Stage 1 (Conditional equicharacteristic vanishing):**
Over `R := z0 k n`, if `ringKrullDim A ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)` for
the diagonal ring `A := T ⧸ (P.map i₁ ⊔ Q.map i₂)` and `ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) < ringKrullDim R`,
then `Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0`. -/
theorem equichar_vanishing_of_diagDim_le
    {k : Type} [Field k] (n : ℕ)
    (P Q : Ideal (z0 k n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 k n))
    (hlt : ringKrullDim (z0 k n ⧸ P) + ringKrullDim (z0 k n ⧸ Q) < ringKrullDim (z0 k n))
    (hA_le :
      let R := z0 k n
      let T := z0 R n
      let i₁ : R →+* T := z15 (z13 k n) n
      let i₂ : R →+* T := z13 R n
      ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) ≤
        ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)) :
    Module.intersectionMultiplicity (z0 k n) (z0 k n ⧸ P) (z0 k n ⧸ Q) = 0 := by
  let R := z0 k n
  let T := z0 R n
  let i₁ : R →+* T := z15 (z13 k n) n
  let i₂ : R →+* T := z13 R n
  let I : Ideal T := P.map i₁ ⊔ Q.map i₂
  let A := T ⧸ I
  let qA : T →+* A := Ideal.Quotient.mk I
  let S := T ⧸ Q.map i₂
  let qS : T →+* S := Ideal.Quotient.mk (Q.map i₂)
  have _ : IsLocalRing (R ⧸ Q) := z36 Q
  have _ : IsAdicComplete (maximalIdeal (R ⧸ Q)) (R ⧸ Q) := z43 Q
  obtain ⟨eT, heT_C, heT_var, heT_symm_C, heT_symm_var⟩ :=
    z47 R n (fun j => z14 k j) (fun j => z18 j)
  let Δ_list : List T := (z124 R n).map eT.symm
  let Δ : Ideal T := ofList Δ_list
  have hΔ_reg : z110 T Δ_list := z129 eT.symm (z124 R n) (z131 R n)
  let π : T →+* R := (z48 R n).comp eT.toRingHom
  have hπ_i₂ : ∀ r : R, π (i₂ r) = r := fun r => by
    change z48 R n (eT (z13 R n r)) = r
    rw [heT_C, z49]
  have hπ_var : ∀ j : Fin n, π (z14 R j) = z14 k j := fun j => by
    change z48 R n (eT (z14 R j)) = z14 k j
    rw [heT_var, map_add, z50, zero_add, z49]
  have hπ_i₁ : ∀ r : R, π (i₁ r) = r := by
    have q29 : π.comp i₁ = RingHom.id R := by
      refine z45 (C := k) (n := n) (π.comp i₁) (RingHom.id R)
        (fun c => by
          change π (z15 (z13 k n) n (z13 k n c)) = z13 k n c
          rw [z19]
          exact hπ_i₂ (z13 k n c))
        (fun j => by
          change π (z15 (z13 k n) n (z14 k j)) = z14 k j
          rw [z20]
          exact hπ_var j)
        (fun j => by
          change π (z15 (z13 k n) n (z14 k j)) ∈ maximalIdeal R
          rw [z20, hπ_var j]
          exact z18 j)
    exact fun r => RingHom.congr_fun q29 r
  have hker_π : RingHom.ker π = Δ := by
    ext t
    rw [RingHom.mem_ker]
    change eT t ∈ RingHom.ker (z48 R n) ↔ t ∈ ofList ((z124 R n).map eT.symm)
    rw [z51 R n, ← z126 R n]
    have q32 : ofList ((z124 R n).map eT.symm) = (ofList (z124 R n)).map eT.symm.toRingHom := by
      rw [ofList, ofList, map_span]
      congr 1
      ext y
      simp
    rw [q32, mem_map_iff_of_surjective eT.symm.toRingHom eT.symm.surjective]
    exact ⟨fun ht => ⟨eT t, ht, eT.symm_apply_apply t⟩, fun ⟨u, hu, hut⟩ => by
      have hu' : eT.symm u = t := hut
      rw [← hu', eT.apply_symm_apply]
      exact hu⟩
  let eS : S ≃+* z0 (R ⧸ Q) n := z27 Q n
  let fRS : R →+* S := qS.comp i₁
  have q5 : letI : Algebra R S := fRS.toAlgebra; Module.Flat R S := by
    let _ : Algebra R S := fRS.toAlgebra
    let gk : k →+* R ⧸ Q := (Ideal.Quotient.mk Q).comp (z13 k n)
    let _ : Algebra R (z0 (R ⧸ Q) n) := (z15 gk n).toAlgebra
    have : Module.Flat R (z0 (R ⧸ Q) n) := flat_z0_of_field gk n
    have q30 : ∀ r : R, eS (algebraMap R S r) = algebraMap R (z0 (R ⧸ Q) n) r := by
      have heq : eS.toRingHom.comp fRS = z15 gk n := by
        refine z45 (C := k) (n := n) (eS.toRingHom.comp fRS) (z15 gk n)
          (fun c => by
            change eS (qS (i₁ (z13 k n c))) = z15 gk n (z13 k n c)
            rw [z19, z19]
            change z15 (Ideal.Quotient.mk Q) n (z13 R n (z13 k n c)) = _
            rw [z19]
            rfl)
          (fun j => by
            change eS (qS (i₁ (z14 k j))) = z15 gk n (z14 k j)
            rw [z20, z20]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) = _
            rw [z20])
          (fun j => by
            change eS (qS (i₁ (z14 k j))) ∈ maximalIdeal (z0 (R ⧸ Q) n)
            rw [show eS (qS (i₁ (z14 k j))) = z14 (R ⧸ Q) j from by
              change z15 (Ideal.Quotient.mk Q) n (i₁ (z14 k j)) = _
              rw [z20, z20]]
            exact z18 j)
      exact fun r => RingHom.congr_fun heq r
    exact z74 (RingEquiv.refl R) eS q30
  have q23 : ∀ q : ℕ, Subsingleton (z56 T S (T ⧸ Δ) (q + 1)) := by
    have q27 : (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q) = maximalIdeal R :=
      eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have q7 : ∀ j : Fin n, Ideal.Quotient.mk Q (z14 k j) ∈ maximalIdeal (R ⧸ Q) := fun j => by
      change z14 k j ∈ (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q)
      rw [q27]
      exact z18 j
    obtain ⟨eS_shift, _, _, heSs_symm_C, heSs_symm_var⟩ :=
      z47 (R ⧸ Q) n (fun j => Ideal.Quotient.mk Q (z14 k j)) q7
    have q6 : ∀ t : T, eS (qS (eT.symm t)) = eS_shift.symm (eS (qS t)) := by
      have heq : (eS.toRingHom.comp qS).comp eT.symm.toRingHom =
          eS_shift.symm.toRingHom.comp (eS.toRingHom.comp qS) := by
        refine z45 (C := R) (n := n) _ _
          (fun r => by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              heT_symm_C]
            change z15 (Ideal.Quotient.mk Q) n (z13 R n r) =
              eS_shift.symm (z15 (Ideal.Quotient.mk Q) n (z13 R n r))
            rw [z19, heSs_symm_C])
          (fun j => by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              heT_symm_var, map_sub]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) -
                z15 (Ideal.Quotient.mk Q) n (z13 R n (z14 k j)) =
              eS_shift.symm (z15 (Ideal.Quotient.mk Q) n (z14 R j))
            rw [z20, z19, heSs_symm_var])
          (fun j => by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              heT_symm_var, map_sub]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) -
                z15 (Ideal.Quotient.mk Q) n (z13 R n (z14 k j)) ∈
              maximalIdeal (z0 (R ⧸ Q) n)
            rw [z20, z19]
            exact (maximalIdeal (z0 (R ⧸ Q) n)).sub_mem (z18 j) (z17 n (q7 j)))
      exact fun t => RingHom.congr_fun heq t
    have q0 : ∀ m : ℕ, (z124 R m).map (z15 (Ideal.Quotient.mk Q) m) = z124 (R ⧸ Q) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [z124, List.map_cons, List.map_map]
        congr 1
        · exact PowerSeries.map_X _
        · rw [← ihm, List.map_map]
          congr 1
          funext x
          change PowerSeries.map (z15 (Ideal.Quotient.mk Q) m) (PowerSeries.C x) =
            PowerSeries.C (z15 (Ideal.Quotient.mk Q) m x)
          exact PowerSeries.map_C (z15 (Ideal.Quotient.mk Q) m) x
    have hΔS_eq : Δ_list.map qS = (z124 (R ⧸ Q) n).map (eS_shift.symm.trans eS.symm) := by
      have h1 : (z124 R n).map (fun t => eS (qS (eT.symm t))) =
          (z124 (R ⧸ Q) n).map eS_shift.symm := by
        rw [← q0 n, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        exact q6 t
      calc Δ_list.map qS
          = (z124 R n).map (fun t => eS.symm (eS (qS (eT.symm t)))) := by
            simp only [Δ_list, List.map_map]
            refine List.map_congr_left fun t _ => ?_
            simp
        _ = ((z124 R n).map (fun t => eS (qS (eT.symm t)))).map eS.symm := by
            rw [List.map_map]; rfl
        _ = ((z124 (R ⧸ Q) n).map eS_shift.symm).map eS.symm := by rw [h1]
        _ = (z124 (R ⧸ Q) n).map (eS_shift.symm.trans eS.symm) := by rw [List.map_map]; rfl
    have q14 : z110 S (Δ_list.map qS) := by
      rw [hΔS_eq]
      exact z129 (eS_shift.symm.trans eS.symm) (z124 (R ⧸ Q) n) (z131 (R ⧸ Q) n)
    have q13 : z110 (R := T) S Δ_list := z130 Δ_list S q14
    intro q
    obtain ⟨e⟩ := z114 Δ_list hΔ_reg S (q + 1)
    have _ : Subsingleton (z94 T S Δ_list (q + 1)) := z111 Δ_list S q13 q
    exact e.toEquiv.subsingleton
  have hi₁_loc : ∀ r ∈ maximalIdeal R, i₁ r ∈ maximalIdeal T := fun r hr =>
    z23 (fun c hc => z17 n hc) n hr
  have q3 : I ≤ maximalIdeal T := by
    refine sup_le ?_ ?_
    · rw [map_le_iff_le_comap]
      intro r hr
      exact hi₁_loc r (le_maximalIdeal ‹P.IsPrime›.ne_top hr)
    · rw [map_le_iff_le_comap]
      intro r hr
      exact z17 n (le_maximalIdeal ‹Q.IsPrime›.ne_top hr)
  have q2 : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q3
  have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr q2
  have _ : IsLocalRing A := z36 I
  have q1 : (maximalIdeal A).comap qA = maximalIdeal T :=
    eq_maximalIdeal (comap_isMaximal_of_surjective qA Ideal.Quotient.mk_surjective)
  have q4 : Surjective ((residue A).comp (qA.comp i₁)) := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨r, hr⟩ := z35 (C := R) n (residue T t)
    refine ⟨r, ?_⟩
    change residue A (qA (i₁ r)) = residue A (qA t)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub, ← mem_comap, q1]
    have q18 : i₁ r - i₂ r ∈ maximalIdeal T := by
      have hΔ_le : Δ ≤ maximalIdeal T := by
        change ofList Δ_list ≤ maximalIdeal T
        rw [ofList, span_le]
        intro w hw
        rw [Set.mem_ofPred_eq, List.mem_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        have q22 : v ∈ maximalIdeal T := z127 R n v hv
        by_contra hnu
        have hu : IsUnit (eT.symm v) := by
          by_contra h
          exact hnu ((mem_maximalIdeal (eT.symm v)).mpr h)
        have q33 : IsUnit v := by
          have := hu.map eT.toRingHom
          simpa using this
        exact (mem_maximalIdeal v).mp q22 q33
      exact hΔ_le (by rw [← hker_π, RingHom.mem_ker, map_sub, hπ_i₁, hπ_i₂, sub_self])
    have q24 : i₂ r - t ∈ maximalIdeal T := by
      rw [← residue_eq_zero_iff, map_sub]
      change ((residue T).comp (z13 R n)) r - residue T t = 0
      rw [hr, sub_self]
    have hsplit : i₁ r - t = (i₁ r - i₂ r) + (i₂ r - t) := by ring
    rw [hsplit]
    exact (maximalIdeal T).add_mem q18 q24
  let Δ_A : List A := Δ_list.map qA
  have hΔ_A_len : Δ_A.length = n := by simp [Δ_A, Δ_list, z125]
  have hΔ_A_max : ∀ z ∈ Δ_A, z ∈ maximalIdeal A := fun z hz => by
    rw [List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have q22 : v ∈ maximalIdeal T := z127 R n v hv
    have q21 : eT.symm v ∈ maximalIdeal T := by
      by_contra hnu
      have hu : IsUnit (eT.symm v) := by
        by_contra h
        exact hnu ((mem_maximalIdeal (eT.symm v)).mpr h)
      have q33 : IsUnit v := by
        have := hu.map eT.toRingHom
        simpa using this
      exact (mem_maximalIdeal v).mp q22 q33
    change eT.symm v ∈ (maximalIdeal A).comap qA
    rw [q1]
    exact q21
  have hΔ_A_rad : (annihilator A A ⊔ ofList Δ_A).radical = maximalIdeal A := by
    have q26 : annihilator A A = ⊥ := by
      ext a
      simp only [Module.mem_annihilator, Ideal.mem_bot]
      exact ⟨fun h => by simpa using h 1, fun h x => by rw [h, zero_smul]⟩
    rw [q26, bot_sup_eq]
    refine le_antisymm ?_ ?_
    · rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff, ofList, span_le]
      exact fun z hz => hΔ_A_max z hz
    · intro a ha
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
      have q20 : t ∈ maximalIdeal T := q1 ▸ ha
      have hπt_max : π t ∈ maximalIdeal R := by
        have q17 : eT t ∈ maximalIdeal T := by
          by_contra hnu
          have hu : IsUnit (eT t) := by
            by_contra h
            exact hnu ((mem_maximalIdeal (eT t)).mpr h)
          have q31 : IsUnit t := by
            have := hu.map eT.symm.toRingHom
            simpa using this
          exact (mem_maximalIdeal t).mp q20 q31
        have q15 : ∀ m : ℕ, ∀ f ∈ maximalIdeal (z0 R m), z48 R m f ∈ maximalIdeal R := by
          intro m
          induction m with
          | zero => exact fun f hf => hf
          | succ m ihm =>
            intro f hf
            exact ihm (PowerSeries.constantCoeff f) ((z3 f).mp hf)
        exact q15 n (eT t) q17
      rw [← hPQ] at hπt_max
      obtain ⟨kpow, hk⟩ := hπt_max
      rw [Submodule.mem_sup] at hk
      obtain ⟨p', hp', q', hq', hpq⟩ := hk
      let d : T := t ^ kpow - (i₁ p' + i₂ q')
      have q19 : d ∈ Δ := by
        rw [← hker_π, RingHom.mem_ker]
        dsimp only [d]
        rw [map_sub, map_add, map_pow, hπ_i₁, hπ_i₂, ← hpq, sub_self]
      have hmap_Δ : ofList Δ_A = Δ.map qA := by
        change ofList Δ_A = (ofList Δ_list).map qA
        rw [ofList, ofList, map_span]
        congr 1
        ext y
        simp [Δ_A]
      refine ⟨kpow, ?_⟩
      rw [hmap_Δ, ← map_pow]
      have q35 : qA (t ^ kpow) = qA d := by
        dsimp only [d]
        rw [map_sub, map_add,
          Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ hp')),
          Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hq')),
          add_zero, sub_zero]
      rw [q35]
      exact mem_map_of_mem qA q19
  have hQ₂_le : Q.map i₂ ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp π) := by
    rw [map_le_iff_le_comap]
    intro q hq
    rw [mem_comap, RingHom.mem_ker, RingHom.comp_apply, hπ_i₂]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have q11 : ∀ q ∈ Q, ∃ d ∈ ofList Δ_list, qS (i₁ q) = qS d := fun q hq =>
    ⟨i₁ q - i₂ q,
      by change i₁ q - i₂ q ∈ Δ; rw [← hker_π, RingHom.mem_ker, map_sub, hπ_i₁, hπ_i₂, sub_self],
      by rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_map_of_mem i₂ hq), sub_zero]⟩
  have q16 : ∀ i : ℕ, Module.length R (z56 R (R ⧸ P) (R ⧸ Q) i) =
      Module.length A (z94 A A Δ_A i) :=
    @z147 R T _ _ _ _ _ _ i₁.toAlgebra P Q (Q.map i₂) I rfl ‹IsLocalRing A›
      Δ_list π hπ_i₁ hker_π hQ₂_le q11 hΔ_reg q5 q23 hi₁_loc q4
  obtain ⟨_, hchi_zero, _⟩ := z123 Δ_A hΔ_A_max A (Or.inl hΔ_A_rad)
  have hdimR : ringKrullDim R = (n : WithBot ℕ∞) := by
    change ringKrullDim (z0 k n) = (n : WithBot ℕ∞)
    rw [z11 k n, ringKrullDim_eq_zero_of_field k, zero_add]
  have hsupp_lt : supportDim A A < (Δ_A.length : WithBot ℕ∞) := by
    rw [hΔ_A_len, Module.supportDim_self_eq_ringKrullDim, ← hdimR]
    exact hA_le.trans_lt hlt
  have q34 : z115 A A Δ_A = 0 := hchi_zero hsupp_lt
  have q10 : intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = z115 A A Δ_A := by
    unfold intersectionMultiplicity z115
    rw [hΔ_A_len]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [q16 i]
    · intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      push Not at hge
      have hgt : Δ_A.length < i := by omega
      have _ : Subsingleton (z94 A A Δ_A i) := z95 Δ_A i hgt
      have h0 : Module.length R (z56 R (R ⧸ P) (R ⧸ Q) i) = 0 := by
        rw [q16 i, Module.length_eq_zero]
      exact hi (by rw [h0]; simp)
  rw [q10]
  exact q34

/-- **Stage 2 (Parameter-system upper bound on the diagonal quotient):**
Choosing systems of parameters on `R ⧸ P` and `R ⧸ Q` and lifting them into `A` yields
`dim (R ⧸ P) + dim (R ⧸ Q)` generators of an `maximalIdeal A`-primary ideal, so
`ringKrullDim A ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`. -/
theorem equichar_diagDim_le
    {k : Type} [Field k] (n : ℕ)
    (P Q : Ideal (z0 k n)) [P.IsPrime] [Q.IsPrime] :
    let R := z0 k n
    let T := z0 R n
    let i₁ : R →+* T := z15 (z13 k n) n
    let i₂ : R →+* T := z13 R n
    ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) ≤
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
  classical
  intro R T i₁ i₂
  let I : Ideal T := P.map i₁ ⊔ Q.map i₂
  have hi₁_loc : ∀ r ∈ maximalIdeal R, i₁ r ∈ maximalIdeal T := fun r hr =>
    z23 (fun c hc => z17 n hc) n hr
  have hI_le : I ≤ maximalIdeal T := by
    refine sup_le ?_ ?_
    · rw [map_le_iff_le_comap]
      intro r hr
      exact hi₁_loc r (le_maximalIdeal ‹P.IsPrime›.ne_top hr)
    · rw [map_le_iff_le_comap]
      intro r hr
      exact z17 n (le_maximalIdeal ‹Q.IsPrime›.ne_top hr)
  have hI_ne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hI_le
  let A := T ⧸ I
  let qA : T →+* A := Ideal.Quotient.mk I
  have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  have _ : IsLocalRing A := z36 I
  have hqA_max : (maximalIdeal A).comap qA = maximalIdeal T :=
    eq_maximalIdeal (comap_isMaximal_of_surjective qA Ideal.Quotient.mk_surjective)
  have _ : IsLocalRing (R ⧸ P) := z36 P
  have _ : IsLocalRing (R ⧸ Q) := z36 Q
  obtain ⟨r, hr⟩ := ringKrullDim_quotient_eq_natCast P ‹P.IsPrime›.ne_top
  obtain ⟨s, hs⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
  obtain ⟨u', hu'_mem, hu'_rad⟩ := z39 r (R ⧸ P) hr
  obtain ⟨v', hv'_mem, hv'_rad⟩ := z39 s (R ⧸ Q) hs
  let u : Fin r → R := fun i => (Ideal.Quotient.mk_surjective (u' i)).choose
  have hu_eq : ∀ i, Ideal.Quotient.mk P (u i) = u' i := fun i =>
    (Ideal.Quotient.mk_surjective (u' i)).choose_spec
  let v : Fin s → R := fun j => (Ideal.Quotient.mk_surjective (v' j)).choose
  have hv_eq : ∀ j, Ideal.Quotient.mk Q (v j) = v' j := fun j =>
    (Ideal.Quotient.mk_surjective (v' j)).choose_spec
  have hmP : (maximalIdeal (R ⧸ P)).comap (Ideal.Quotient.mk P) = maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hmQ : (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q) = maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hu_mem : ∀ i, u i ∈ maximalIdeal R := fun i => by
    rw [← hmP, mem_comap, hu_eq i]
    exact hu'_mem i
  have hv_mem : ∀ j, v j ∈ maximalIdeal R := fun j => by
    rw [← hmQ, mem_comap, hv_eq j]
    exact hv'_mem j
  have hlift_rad : ∀ {J : Ideal R} [J.IsPrime] {m : ℕ} (w : Fin m → R) (w' : Fin m → R ⧸ J)
      (_ : IsLocalRing (R ⧸ J)),
      (∀ i, Ideal.Quotient.mk J (w i) = w' i) →
      (∀ i, w i ∈ maximalIdeal R) →
      (span (Set.range w')).radical = maximalIdeal (R ⧸ J) →
      (span (Set.range w) ⊔ J).radical = maximalIdeal R := by
    intro J _ m w w' _ hw_eq hw_mem hw'_rad
    have hmJ : (maximalIdeal (R ⧸ J)).comap (Ideal.Quotient.mk J) = maximalIdeal R :=
      eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    refine le_antisymm ?_ ?_
    · rw [← (maximalIdeal.isMaximal R).isPrime.radical]
      exact Ideal.radical_mono (sup_le (span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hw_mem i))
        (le_maximalIdeal ‹J.IsPrime›.ne_top))
    · intro x hx
      have hx' : Ideal.Quotient.mk J x ∈ (span (Set.range w')).radical := by
        rw [hw'_rad, ← mem_comap, hmJ]
        exact hx
      obtain ⟨t, ht⟩ := hx'
      rw [← map_pow] at ht
      have hspan_map : span (Set.range w') = (span (Set.range w)).map (Ideal.Quotient.mk J) := by
        rw [map_span]
        congr 1
        ext y
        simp [hw_eq]
      rw [hspan_map, mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ht
      obtain ⟨y, hy_span, hy_eq⟩ := ht
      have hsub : x ^ t - y ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hy_eq, sub_self]
      refine ⟨t, ?_⟩
      have hadd : y + (x ^ t - y) ∈ span (Set.range w) ⊔ J :=
        Ideal.add_mem _ (mem_sup_left hy_span) (mem_sup_right hsub)
      simpa using hadd
  have hu_rad : (span (Set.range u) ⊔ P).radical = maximalIdeal R :=
    hlift_rad u u' inferInstance hu_eq hu_mem hu'_rad
  have hv_rad : (span (Set.range v) ⊔ Q).radical = maximalIdeal R :=
    hlift_rad v v' inferInstance hv_eq hv_mem hv'_rad
  let S_P : Finset A := Finset.univ.image (fun i : Fin r => qA (i₁ (u i)))
  let S_Q : Finset A := Finset.univ.image (fun j : Fin s => qA (i₂ (v j)))
  let S : Finset A := S_P ∪ S_Q
  have hS_jac : (S : Set A) ⊆ Ring.jacobson A := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro a ha
    rw [Finset.mem_coe, Finset.mem_union] at ha
    change a ∈ maximalIdeal A
    rcases ha with ha | ha
    · rw [Finset.mem_image] at ha
      obtain ⟨i, _, rfl⟩ := ha
      change i₁ (u i) ∈ (maximalIdeal A).comap qA
      rw [hqA_max]
      exact hi₁_loc (u i) (hu_mem i)
    · rw [Finset.mem_image] at ha
      obtain ⟨j, _, rfl⟩ := ha
      change i₂ (v j) ∈ (maximalIdeal A).comap qA
      rw [hqA_max]
      exact z17 n (hv_mem j)
  have hS_rad : (span (S : Set A)).radical = maximalIdeal A := by
    refine le_antisymm ?_ ?_
    · rw [← (maximalIdeal.isMaximal A).isPrime.radical]
      refine Ideal.radical_mono (span_le.mpr ?_)
      intro a ha
      rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact hS_jac ha
    · have hmA : maximalIdeal A = (maximalIdeal T).map qA := by
        rw [← hqA_max, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
      rw [hmA, z34 n, Ideal.map_sup]
      refine sup_le ?_ ?_
      · rw [Ideal.map_map, map_le_iff_le_comap]
        intro y hy
        change (qA (i₂ y)) ∈ (span (S : Set A)).radical
        rw [← hv_rad] at hy
        obtain ⟨m, hm⟩ := hy
        refine ⟨m, ?_⟩
        rw [← map_pow, ← map_pow]
        have hle : (span (Set.range v) ⊔ Q).map (qA.comp i₂) ≤ span (S : Set A) := by
          rw [Ideal.map_sup]
          refine sup_le ?_ ?_
          · rw [map_span, span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            exact subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
          · rw [map_le_iff_le_comap]
            intro q hq
            rw [mem_comap, RingHom.comp_apply,
              Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hq))]
            exact Ideal.zero_mem _
        exact hle (mem_map_of_mem (qA.comp i₂) hm)
      · rw [map_span, span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        have hj_eq : z14 R j = i₁ (z14 k j) := (z20 (z13 k n) j).symm
        rw [hj_eq]
        have hy : z14 k j ∈ maximalIdeal R := z18 j
        rw [← hu_rad] at hy
        obtain ⟨m, hm⟩ := hy
        refine ⟨m, ?_⟩
        rw [← map_pow, ← map_pow]
        have hle : (span (Set.range u) ⊔ P).map (qA.comp i₁) ≤ span (S : Set A) := by
          rw [Ideal.map_sup]
          refine sup_le ?_ ?_
          · rw [map_span, span_le]
            rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
            exact subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
          · rw [map_le_iff_le_comap]
            intro p hp
            rw [mem_comap, RingHom.comp_apply,
              Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ hp))]
            exact Ideal.zero_mem _
        exact hle (mem_map_of_mem (qA.comp i₁) hm)
  have hS_ne_top : span (S : Set A) ≠ ⊤ := by
    intro htop
    have hrad_top : (span (S : Set A)).radical = ⊤ := by rw [htop, Ideal.radical_top]
    rw [hS_rad] at hrad_top
    exact (maximalIdeal.isMaximal A).ne_top hrad_top
  have _ : Nontrivial (A ⧸ span (S : Set A)) := Ideal.Quotient.nontrivial_iff.mpr hS_ne_top
  have hdim_quot : ringKrullDim (A ⧸ span (S : Set A)) = 0 := by
    have hle0 : ringKrullDim (A ⧸ span (S : Set A)) ≤ 0 := by
      rw [ringKrullDim_quotient, Order.krullDim]
      refine iSup_le fun c => ?_
      by_cases hlen : c.length = 0
      · simp [hlen]
      · exfalso
        have hlt_c : (c 0).1.asIdeal < (c ⟨1, by omega⟩).1.asIdeal :=
          c.strictMono (by simp [Fin.lt_def])
        have hc0_le : (c 0).1.asIdeal ≤ maximalIdeal A :=
          le_maximalIdeal (c 0).1.isPrime.ne_top
        have hc0_ge : maximalIdeal A ≤ (c 0).1.asIdeal := by
          rw [← hS_rad, ← (c 0).1.isPrime.radical]
          exact Ideal.radical_mono (c 0).2
        have hc0_eq : (c 0).1.asIdeal = maximalIdeal A := le_antisymm hc0_le hc0_ge
        have hc1_le : (c ⟨1, by omega⟩).1.asIdeal ≤ maximalIdeal A :=
          le_maximalIdeal (c ⟨1, by omega⟩).1.isPrime.ne_top
        rw [hc0_eq] at hlt_c
        exact not_lt_of_ge hc1_le hlt_c
    exact le_antisymm hle0 (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ span (S : Set A)))
  have hS_card : S.card ≤ r + s := by
    calc S.card
        ≤ S_P.card + S_Q.card := Finset.card_union_le S_P S_Q
      _ ≤ (Finset.univ : Finset (Fin r)).card + (Finset.univ : Finset (Fin s)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = r + s := by simp
  have hle_card := ringKrullDim_le_ringKrullDim_quotient_add_card S hS_jac
  rw [hdim_quot, zero_add] at hle_card
  have hcast : ((S.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
    rw [hr, hs]
    exact_mod_cast hS_card
  exact hle_card.trans hcast

/-- Corollary combining `equichar_diagDim_le` and `z54.1`: under `(P ⊔ Q).radical = maximalIdeal R`,
the diagonal quotient dimension equals `ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`. -/
theorem equichar_diagDim_eq
    {k : Type} [Field k] (n : ℕ)
    (P Q : Ideal (z0 k n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 k n)) :
    let R := z0 k n
    let T := z0 R n
    let i₁ : R →+* T := z15 (z13 k n) n
    let i₂ : R →+* T := z13 R n
    ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) =
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) :=
  le_antisymm (equichar_diagDim_le n P Q) (z54 n P Q hPQ).1

/-- **Stage 3a (Power-series equicharacteristic vanishing):**
Unconditional vanishing of `Module.intersectionMultiplicity` over `z0 k n` under strict
dimension inequality. -/
theorem equichar_powerSeries_vanishing
    {k : Type} [Field k] (n : ℕ)
    (P Q : Ideal (z0 k n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 k n))
    (hlt : ringKrullDim (z0 k n ⧸ P) + ringKrullDim (z0 k n ⧸ Q) < ringKrullDim (z0 k n)) :
    Module.intersectionMultiplicity (z0 k n) (z0 k n ⧸ P) (z0 k n ⧸ Q) = 0 :=
  equichar_vanishing_of_diagDim_le n P Q hPQ hlt (equichar_diagDim_le n P Q)

/-- **Stage 3b (Complete equicharacteristic regular local ring vanishing):**
Full equicharacteristic branch of
`OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2`. -/
theorem equichar_complete_regularLocal_vanishing
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (heqchar : (ringChar (ResidueField S) : S) = 0)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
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
  obtain ⟨d, ⟨e⟩⟩ := z226 S heqchar
  let P' : Ideal (z0 (ResidueField S) d) := P.comap e.toRingHom
  let Q' : Ideal (z0 (ResidueField S) d) := Q.comap e.toRingHom
  have _ : P'.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have _ : Q'.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hmax_comap : (maximalIdeal S).comap e.toRingHom = maximalIdeal (z0 (ResidueField S) d) :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective)
  have hPQ' : (P' ⊔ Q').radical = maximalIdeal (z0 (ResidueField S) d) := by
    have hsup : P' ⊔ Q' = (P ⊔ Q).comap e.toRingHom := by
      ext x
      simp only [Ideal.mem_comap, Submodule.mem_sup, P', Q']
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨e a, ha, e b, hb, (map_add e a b).symm⟩
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨e.symm a, by simpa using ha, e.symm b, by simpa using hb, ?_⟩
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hab]
        rfl
    rw [hsup, ← Ideal.comap_radical, hPQ, hmax_comap]
  have hmapP : P'.map e.toRingHom = P :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective P
  have hmapQ : Q'.map e.toRingHom = Q :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective Q
  have hdP : ringKrullDim (z0 (ResidueField S) d ⧸ P') = ringKrullDim (S ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv P' P e hmapP.symm)
  have hdQ : ringKrullDim (z0 (ResidueField S) d ⧸ Q') = ringKrullDim (S ⧸ Q) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv Q' Q e hmapQ.symm)
  have hdS : ringKrullDim (z0 (ResidueField S) d) = ringKrullDim S :=
    ringKrullDim_eq_of_ringEquiv e
  have hlt' : ringKrullDim (z0 (ResidueField S) d ⧸ P') +
      ringKrullDim (z0 (ResidueField S) d ⧸ Q') < ringKrullDim (z0 (ResidueField S) d) := by
    rw [hdP, hdQ, hdS]
    exact hlt
  have hchi : Module.intersectionMultiplicity (z0 (ResidueField S) d)
      (z0 (ResidueField S) d ⧸ P') (z0 (ResidueField S) d ⧸ Q') = 0 :=
    equichar_powerSeries_vanishing d P' Q' hPQ' hlt'
  rw [← z229 e P Q]
  exact hchi

#print axioms equichar_vanishing_of_diagDim_le
#print axioms equichar_diagDim_le
#print axioms equichar_diagDim_eq
#print axioms equichar_powerSeries_vanishing
#print axioms equichar_complete_regularLocal_vanishing

end SerreHandoff
