import EquicharVanishing
import HypersurfaceVanishingBase

/-!
# Unramified Mixed-Characteristic Vanishing Branch for `R1.H3.R1.H2`

This file machine-checks the complete unramified mixed-characteristic branch (and unifies both
non-ramified regimes) of `OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2`:

Let `(S, m)` be a complete unramified mixed-characteristic regular local ring, reduced via Cohen's
structure theorem (`cohen_unramified_structure`, ported from `z227`) to `R := z0 V n` where `(V, (p))`
is a complete DVR (`dim R = n + 1`), and let `g := z13 V n p`. Splitting by whether `g ∈ P` and `g ∈ Q`:

1. **`g ∈ P ∧ g ∈ Q`** (`unramified_vanishing_of_mem_both`): `R ⧸ (g) ≃+* z0 (V ⧸ m_V) n` is regular,
   so `SerreH4Proof.serre_h4_main` gives `Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0`
   directly (without even needing the strict dimension hypothesis).
2. **Remaining cases (`g ∉ Q` or `g ∉ P`)**:
   - **Stage 1 (`unramified_vanishing_of_diagDim_add_one_le`)**: Over `R = z0 V n` (`dim R = n + 1`),
     the diagonal Koszul sequence `Δ_A` has length `n`. Assuming `g ∉ Q`, the strict dimension bound
     `dim(R/P) + dim(R/Q) < n + 1` together with the diagonal bound `dim A + 1 ≤ dim(R/P) + dim(R/Q)`
     cancels `+1` against the DVR base dimension to yield `dim A < n = Δ_A.length`, whence
     `z147` + `z123.2.1` give `χ(R/P, R/Q) = 0`.
   - **Stage 2 (`unramified_diagDim_add_one_le_of_notMem_right`, `_left`, `unramified_diagDim_add_one_le`)**:
     Using `ringKrullDim (R ⧸ (J ⊔ span {g})) + 1 = ringKrullDim (R ⧸ J)` when `g ∉ J`, lifted
     systems of parameters in `R ⧸ P`, `R ⧸ Q` (or mod `g`) plus the shared uniformizer relation
     `i₁ g = i₂ g` give a generating set of an `maximalIdeal A`-primary ideal of cardinality at most
     `dim(R/P) + dim(R/Q) - 1`, proving `ringKrullDim A + 1 ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`.
3. **Stage 3 (`unramified_powerSeries_vanishing`, `unramified_complete_regularLocal_vanishing`,
   `nonramified_complete_regularLocal_vanishing`)**: Full unconditional vanishing for `z0 V n`,
   arbitrary complete unramified mixed-characteristic regular local rings, and all non-ramified
   complete regular local rings.
-/

open IsLocalRing Module Ideal TensorProduct Function OMA.H2Proof
  OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1

namespace SerreHandoff

/-- **Case 1 (`p ∈ P ∩ Q`)**: When `g := z13 V n p` belongs to both `P` and `Q`, the hypersurface
quotient `R ⧸ (g)` is regular, so `SerreH4Proof.serre_h4_main` gives `χ(R/P, R/Q) = 0`. -/
theorem unramified_vanishing_of_mem_both
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (p : V) (hp : maximalIdeal V = span {p})
    (n : ℕ) (P Q : Ideal (z0 V n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 V n))
    (hpP : z13 V n p ∈ P) (hpQ : z13 V n p ∈ Q) :
    Module.intersectionMultiplicity (z0 V n) (z0 V n ⧸ P) (z0 V n ⧸ Q) = 0 := by
  let R := z0 V n
  let g : R := z13 V n p
  have hp_irr : Irreducible p :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mpr hp
  have hg_mem : g ∈ maximalIdeal R := z17 n (hp ▸ subset_span rfl)
  have hg_ne : g ≠ 0 := fun h0 =>
    hp_irr.ne_zero (z16 V n (h0.trans (map_zero _).symm))
  have hspan_eq : Ideal.span {g} = (maximalIdeal V).map (z13 V n) := by
    rw [hp, Ideal.map_span, Set.image_singleton]
  let k := V ⧸ maximalIdeal V
  let _ : Field k := Ideal.Quotient.field (maximalIdeal V)
  let eBar : (R ⧸ Ideal.span {g}) ≃+* z0 k n :=
    (Ideal.quotEquivOfEq hspan_eq).trans (z27 (maximalIdeal V) n)
  have _ : Nontrivial (R ⧸ Ideal.span {g}) :=
    eBar.toEquiv.nontrivial_congr.mpr inferInstance
  have _ : IsLocalRing (R ⧸ Ideal.span {g}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {g})) Ideal.Quotient.mk_surjective
  have hRbar_reg : IsRegularLocalRing (R ⧸ Ideal.span {g}) :=
    IsRegularLocalRing.of_ringEquiv eBar.symm
  exact SerreH4Proof.serre_h4_main R g hg_mem hg_ne hRbar_reg P Q hpP hpQ hPQ

/-- **Stage 1 (Conditional unramified vanishing when `p ∉ Q`)**:
Over `R := z0 V n` (`ringKrullDim R = n + 1`), if `z13 V n p ∉ Q` and the diagonal ring `A`
satisfies `ringKrullDim A + 1 ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`, then
`ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) < ringKrullDim R` cancels `+1` to give
`ringKrullDim A < n = Δ_A.length`, yielding `Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Q) = 0`. -/
theorem unramified_vanishing_of_diagDim_add_one_le
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] (p : V) (hp : maximalIdeal V = span {p})
    (n : ℕ) (P Q : Ideal (z0 V n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 V n))
    (hpQ : z13 V n p ∉ Q)
    (hlt : ringKrullDim (z0 V n ⧸ P) + ringKrullDim (z0 V n ⧸ Q) < ringKrullDim (z0 V n))
    (hA_le :
      let R := z0 V n
      let T := z0 R n
      let i₁ : R →+* T := z15 (z13 V n) n
      let i₂ : R →+* T := z13 R n
      ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤
        ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)) :
    Module.intersectionMultiplicity (z0 V n) (z0 V n ⧸ P) (z0 V n ⧸ Q) = 0 := by
  let R := z0 V n
  let T := z0 R n
  let i₁ : R →+* T := z15 (z13 V n) n
  let i₂ : R →+* T := z13 R n
  let I : Ideal T := P.map i₁ ⊔ Q.map i₂
  let A := T ⧸ I
  let qA : T →+* A := Ideal.Quotient.mk I
  let S := T ⧸ Q.map i₂
  let qS : T →+* S := Ideal.Quotient.mk (Q.map i₂)
  have _ : IsLocalRing (R ⧸ Q) := z36 Q
  have _ : IsAdicComplete (maximalIdeal (R ⧸ Q)) (R ⧸ Q) := z43 Q
  obtain ⟨eT, heT_C, heT_var, heT_symm_C, heT_symm_var⟩ :=
    z47 R n (fun j => z14 V j) (fun j => z18 j)
  let Δ_list : List T := (z124 R n).map eT.symm
  let Δ : Ideal T := ofList Δ_list
  have hΔ_reg : z110 T Δ_list := z129 eT.symm (z124 R n) (z131 R n)
  let π : T →+* R := (z48 R n).comp eT.toRingHom
  have hπ_i₂ : ∀ r : R, π (i₂ r) = r := fun r => by
    change z48 R n (eT (z13 R n r)) = r
    rw [heT_C, z49]
  have hπ_var : ∀ j : Fin n, π (z14 R j) = z14 V j := fun j => by
    change z48 R n (eT (z14 R j)) = z14 V j
    rw [heT_var, map_add, z50, zero_add, z49]
  have hπ_i₁ : ∀ r : R, π (i₁ r) = r := by
    have q29 : π.comp i₁ = RingHom.id R := by
      refine z45 (C := V) (n := n) (π.comp i₁) (RingHom.id R)
        (fun c => by
          change π (z15 (z13 V n) n (z13 V n c)) = z13 V n c
          rw [z19]
          exact hπ_i₂ (z13 V n c))
        (fun j => by
          change π (z15 (z13 V n) n (z14 V j)) = z14 V j
          rw [z20]
          exact hπ_var j)
        (fun j => by
          change π (z15 (z13 V n) n (z14 V j)) ∈ maximalIdeal R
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
    let gV : V →+* R ⧸ Q := (Ideal.Quotient.mk Q).comp (z13 V n)
    have q8 : gV p ∈ maximalIdeal (R ⧸ Q) := by
      have q25 : (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q) = maximalIdeal R :=
        eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
      change z13 V n p ∈ (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q)
      rw [q25]
      exact z17 n (hp ▸ subset_span rfl)
    have q12 : gV p ≠ 0 := fun h0 => hpQ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let _ : Algebra R (z0 (R ⧸ Q) n) := (z15 gV n).toAlgebra
    have _ : Module.Flat R (z0 (R ⧸ Q) n) := z77 gV p hp q8 q12 n
    have q30 : ∀ r : R, eS (algebraMap R S r) = algebraMap R (z0 (R ⧸ Q) n) r := by
      have heq : eS.toRingHom.comp fRS = z15 gV n := by
        refine z45 (C := V) (n := n) (eS.toRingHom.comp fRS) (z15 gV n)
          (fun c => by
            change eS (qS (i₁ (z13 V n c))) = z15 gV n (z13 V n c)
            rw [z19, z19]
            change z15 (Ideal.Quotient.mk Q) n (z13 R n (z13 V n c)) = _
            rw [z19]
            rfl)
          (fun j => by
            change eS (qS (i₁ (z14 V j))) = z15 gV n (z14 V j)
            rw [z20, z20]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) = _
            rw [z20])
          (fun j => by
            change eS (qS (i₁ (z14 V j))) ∈ maximalIdeal (z0 (R ⧸ Q) n)
            rw [show eS (qS (i₁ (z14 V j))) = z14 (R ⧸ Q) j from by
              change z15 (Ideal.Quotient.mk Q) n (i₁ (z14 V j)) = _
              rw [z20, z20]]
            exact z18 j)
      exact fun r => RingHom.congr_fun heq r
    exact z74 (RingEquiv.refl R) eS q30
  have q23 : ∀ q : ℕ, Subsingleton (z56 T S (T ⧸ Δ) (q + 1)) := by
    have q27 : (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q) = maximalIdeal R :=
      eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have q7 : ∀ j : Fin n, Ideal.Quotient.mk Q (z14 V j) ∈ maximalIdeal (R ⧸ Q) := fun j => by
      change z14 V j ∈ (maximalIdeal (R ⧸ Q)).comap (Ideal.Quotient.mk Q)
      rw [q27]
      exact z18 j
    obtain ⟨eS_shift, _, _, heSs_symm_C, heSs_symm_var⟩ :=
      z47 (R ⧸ Q) n (fun j => Ideal.Quotient.mk Q (z14 V j)) q7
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
                z15 (Ideal.Quotient.mk Q) n (z13 R n (z14 V j)) =
              eS_shift.symm (z15 (Ideal.Quotient.mk Q) n (z14 R j))
            rw [z20, z19, heSs_symm_var])
          (fun j => by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              heT_symm_var, map_sub]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) -
                z15 (Ideal.Quotient.mk Q) n (z13 R n (z14 V j)) ∈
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
  have hV_dim : ringKrullDim V = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one V
  have hdimR : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    change ringKrullDim (z0 V n) = ((n + 1 : ℕ) : WithBot ℕ∞)
    rw [z11 V n, hV_dim, add_comm]
    push_cast
    rfl
  have hA_lt1 : ringKrullDim A + 1 < ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hdimR]
    exact hA_le.trans_lt hlt
  have hA_lt : ringKrullDim A < (n : WithBot ℕ∞) := by
    cases hd : ringKrullDim A with
    | bot => simp
    | coe a =>
      rw [hd] at hA_lt1
      cases a with
      | top =>
        exfalso
        have htop : (↑(⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (↑(⊤ : ℕ∞) : WithBot ℕ∞) := rfl
        rw [htop] at hA_lt1
        exact not_lt.mpr le_top hA_lt1
      | coe m =>
        have hm : (↑(m : ℕ∞) : WithBot ℕ∞) + 1 = ((m + 1 : ℕ) : WithBot ℕ∞) := by
          push_cast; rfl
        rw [hm] at hA_lt1
        have hnat : m + 1 < n + 1 := by exact_mod_cast hA_lt1
        have hmn : m < n := by omega
        exact_mod_cast hmn
  have hsupp_lt : supportDim A A < (Δ_A.length : WithBot ℕ∞) := by
    rwa [hΔ_A_len, Module.supportDim_self_eq_ringKrullDim]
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

private lemma ringKrullDim_quotient_sup_singleton_succ
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (p : V) (hp : maximalIdeal V = span {p}) (n : ℕ)
    (J : Ideal (z0 V n)) [J.IsPrime] (hpJ : z13 V n p ∉ J) :
    ringKrullDim (z0 V n ⧸ (J ⊔ span {z13 V n p})) + 1 = ringKrullDim (z0 V n ⧸ J) := by
  let R := z0 V n
  have _ : IsLocalRing (R ⧸ J) := z36 J
  let gbar : R ⧸ J := Ideal.Quotient.mk J (z13 V n p)
  have hne : gbar ≠ 0 := fun h => hpJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hreg : gbar ∈ nonZeroDivisors (R ⧸ J) := mem_nonZeroDivisors_of_ne_zero hne
  have hmax : gbar ∈ maximalIdeal (R ⧸ J) := by
    have hmJ : (maximalIdeal (R ⧸ J)).comap (Ideal.Quotient.mk J) = maximalIdeal R :=
      eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    change z13 V n p ∈ (maximalIdeal (R ⧸ J)).comap (Ideal.Quotient.mk J)
    rw [hmJ]
    exact z17 n (hp ▸ subset_span rfl)
  have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    hreg hmax
  have heq : ((R ⧸ J) ⧸ span {gbar}) ≃+* (R ⧸ (J ⊔ span {z13 V n p})) := by
    let g : R →+* (R ⧸ J) ⧸ span {gbar} :=
      (Ideal.Quotient.mk (span {gbar})).comp (Ideal.Quotient.mk J)
    have hsurj : Surjective g := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker : RingHom.ker g = J ⊔ span {z13 V n p} := by
      ext x
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hxJ : x - z13 V n p * r ∈ J := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
          exact sub_eq_zero.mpr hq
        have hmem : (x - z13 V n p * r) + z13 V n p * r ∈ J ⊔ span {z13 V n p} :=
          Ideal.add_mem _ (mem_sup_left hxJ) (mem_sup_right (mem_span_singleton.mpr ⟨r, rfl⟩))
        simpa using hmem
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨r, rfl⟩ := mem_span_singleton.mp hb
        refine ⟨Ideal.Quotient.mk J r, ?_⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul]
    exact ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)).symm
  rw [ringKrullDim_eq_of_ringEquiv heq] at h1
  exact h1

private lemma exists_param_lift_quot
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K : Ideal R) (hK_ne : K ≠ ⊤) :
    ∃ (m : ℕ) (w : Fin m → R),
      ringKrullDim (R ⧸ K) = (m : WithBot ℕ∞) ∧
      (∀ i, w i ∈ maximalIdeal R) ∧
      (span (Set.range w) ⊔ K).radical = maximalIdeal R := by
  have _ : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK_ne
  have _ : IsLocalRing (R ⧸ K) := z36 K
  obtain ⟨m, hm⟩ := ringKrullDim_quotient_eq_natCast K hK_ne
  obtain ⟨w', hw'_mem, hw'_rad⟩ := z39 m (R ⧸ K) hm
  let w : Fin m → R := fun i => (Ideal.Quotient.mk_surjective (w' i)).choose
  have hw_eq : ∀ i, Ideal.Quotient.mk K (w i) = w' i := fun i =>
    (Ideal.Quotient.mk_surjective (w' i)).choose_spec
  have hmK : (maximalIdeal (R ⧸ K)).comap (Ideal.Quotient.mk K) = maximalIdeal R :=
    eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hw_mem : ∀ i, w i ∈ maximalIdeal R := fun i => by
    rw [← hmK, mem_comap, hw_eq i]
    exact hw'_mem i
  have hK_le : K ≤ maximalIdeal R := le_maximalIdeal hK_ne
  have hw_rad : (span (Set.range w) ⊔ K).radical = maximalIdeal R := by
    refine le_antisymm ?_ ?_
    · rw [← (maximalIdeal.isMaximal R).isPrime.radical]
      exact Ideal.radical_mono (sup_le (span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hw_mem i)) hK_le)
    · intro x hx
      have hx' : Ideal.Quotient.mk K x ∈ (span (Set.range w')).radical := by
        rw [hw'_rad, ← mem_comap, hmK]
        exact hx
      obtain ⟨t, ht⟩ := hx'
      rw [← map_pow] at ht
      have hspan_map : span (Set.range w') = (span (Set.range w)).map (Ideal.Quotient.mk K) := by
        rw [map_span]
        congr 1
        ext y
        simp [hw_eq]
      rw [hspan_map, mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ht
      obtain ⟨y, hy_span, hy_eq⟩ := ht
      have hsub : x ^ t - y ∈ K := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hy_eq, sub_self]
      refine ⟨t, ?_⟩
      have hadd : y + (x ^ t - y) ∈ span (Set.range w) ⊔ K :=
        Ideal.add_mem _ (mem_sup_left hy_span) (mem_sup_right hsub)
      simpa using hadd
  exact ⟨m, w, hm, hw_mem, hw_rad⟩

private lemma ringKrullDim_le_of_finset_radical_eq_maximalIdeal
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (S : Finset A)
    (hS_jac : (S : Set A) ⊆ Ring.jacobson A)
    (hS_rad : (span (S : Set A)).radical = maximalIdeal A)
    {N : ℕ} (hcard : S.card ≤ N) :
    ringKrullDim A ≤ (N : WithBot ℕ∞) := by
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
  have hle_card := ringKrullDim_le_ringKrullDim_quotient_add_card S hS_jac
  rw [hdim_quot, zero_add] at hle_card
  exact hle_card.trans (Nat.cast_le.mpr hcard)

/-- **Stage 2a (Diagonal upper bound when `p ∉ Q`)**:
Over `R := z0 V n`, if `z13 V n p ∉ Q` (regardless of whether `z13 V n p ∈ P` and without
requiring `(P ⊔ Q).radical = maximalIdeal R`), then
`ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`. -/
theorem unramified_diagDim_add_one_le_of_notMem_right
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (p : V) (hp : maximalIdeal V = span {p})
    (n : ℕ) (P Q : Ideal (z0 V n)) [P.IsPrime] [Q.IsPrime]
    (hpQ : z13 V n p ∉ Q) :
    let R := z0 V n
    let T := z0 R n
    let i₁ : R →+* T := z15 (z13 V n) n
    let i₂ : R →+* T := z13 R n
    ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤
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
  have hmA : maximalIdeal A = (maximalIdeal T).map qA := by
    rw [← hqA_max, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hg_mem : z13 V n p ∈ maximalIdeal R := z17 n (hp ▸ subset_span rfl)
  have hi₁_g : i₁ (z13 V n p) = i₂ (z13 V n p) := z19 (z13 V n) n p
  have hQg_ne : Q ⊔ span {z13 V n p} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (sup_le (le_maximalIdeal ‹Q.IsPrime›.ne_top) ((span_singleton_le_iff_mem _).mpr hg_mem))
  obtain ⟨s', v, hs', hv_mem, hv_rad⟩ := exists_param_lift_quot (Q ⊔ span {z13 V n p}) hQg_ne
  have hs : ringKrullDim (R ⧸ Q) = ((s' + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_quotient_sup_singleton_succ p hp n Q hpQ, hs']
    push_cast
    rfl
  let S_Q : Finset A := Finset.univ.image (fun j : Fin s' => qA (i₂ (v j)))
  have hS_Q_mem : ∀ a ∈ S_Q, a ∈ maximalIdeal A := fun a ha => by
    rw [Finset.mem_image] at ha
    obtain ⟨j, _, rfl⟩ := ha
    change i₂ (v j) ∈ (maximalIdeal A).comap qA
    rw [hqA_max]
    exact z17 n (hv_mem j)
  by_cases hpP : z13 V n p ∈ P
  · obtain ⟨r, u, hr, hu_mem, hu_rad⟩ := exists_param_lift_quot P ‹P.IsPrime›.ne_top
    let S_P : Finset A := Finset.univ.image (fun i : Fin r => qA (i₁ (u i)))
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
      · exact hS_Q_mem a ha
    have hS_rad : (span (S : Set A)).radical = maximalIdeal A := by
      refine le_antisymm ?_ ?_
      · rw [← (maximalIdeal.isMaximal A).isPrime.radical]
        refine Ideal.radical_mono (span_le.mpr ?_)
        intro a ha
        rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact hS_jac ha
      · rw [hmA, z34 n, Ideal.map_sup]
        refine sup_le ?_ ?_
        · rw [Ideal.map_map, map_le_iff_le_comap]
          intro y hy
          change qA (i₂ y) ∈ (span (S : Set A)).radical
          rw [← hv_rad] at hy
          obtain ⟨m, hm⟩ := hy
          refine ⟨m, ?_⟩
          rw [← map_pow, ← map_pow]
          have hle : (span (Set.range v) ⊔ (Q ⊔ span {z13 V n p})).map (qA.comp i₂) ≤
              span (S : Set A) := by
            rw [Ideal.map_sup, Ideal.map_sup]
            refine sup_le ?_ (sup_le ?_ ?_)
            · rw [map_span, span_le]
              rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
              exact subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
            · rw [map_le_iff_le_comap]
              intro q hq
              rw [mem_comap, RingHom.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hq))]
              exact Ideal.zero_mem _
            · rw [map_span, span_le]
              rintro _ ⟨_, hmem, rfl⟩
              rw [Set.mem_singleton_iff] at hmem
              subst hmem
              rw [RingHom.comp_apply, ← hi₁_g,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ hpP))]
              exact Ideal.zero_mem _
          exact hle (mem_map_of_mem (qA.comp i₂) hm)
        · rw [map_span, span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          have hj_eq : z14 R j = i₁ (z14 V j) := (z20 (z13 V n) j).symm
          rw [hj_eq]
          have hy : z14 V j ∈ maximalIdeal R := z18 j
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
              intro a ha
              rw [mem_comap, RingHom.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ ha))]
              exact Ideal.zero_mem _
          exact hle (mem_map_of_mem (qA.comp i₁) hm)
    have hS_card : S.card ≤ r + s' := by
      calc S.card
          ≤ S_P.card + S_Q.card := Finset.card_union_le S_P S_Q
        _ ≤ (Finset.univ : Finset (Fin r)).card + (Finset.univ : Finset (Fin s')).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = r + s' := by simp
    have hA_le := ringKrullDim_le_of_finset_radical_eq_maximalIdeal S hS_jac hS_rad hS_card
    have hcast : ((r + s' : ℕ) : WithBot ℕ∞) + 1 = ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
      rw [hr, hs]
      push_cast
      ring
    rw [← hcast]
    exact add_le_add hA_le le_rfl
  · have hPg_ne : P ⊔ span {z13 V n p} ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        (sup_le (le_maximalIdeal ‹P.IsPrime›.ne_top) ((span_singleton_le_iff_mem _).mpr hg_mem))
    obtain ⟨r', u, hr', hu_mem, hu_rad⟩ := exists_param_lift_quot (P ⊔ span {z13 V n p}) hPg_ne
    have hr : ringKrullDim (R ⧸ P) = ((r' + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← ringKrullDim_quotient_sup_singleton_succ p hp n P hpP, hr']
      push_cast
      rfl
    let S_P : Finset A := Finset.univ.image (fun i : Fin r' => qA (i₁ (u i)))
    let S : Finset A := insert (qA (i₂ (z13 V n p))) (S_P ∪ S_Q)
    have hg_memA : qA (i₂ (z13 V n p)) ∈ maximalIdeal A := by
      change i₂ (z13 V n p) ∈ (maximalIdeal A).comap qA
      rw [hqA_max]
      exact z17 n hg_mem
    have hS_jac : (S : Set A) ⊆ Ring.jacobson A := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      intro a ha
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at ha
      change a ∈ maximalIdeal A
      rcases ha with rfl | ha | ha
      · exact hg_memA
      · rw [Finset.mem_image] at ha
        obtain ⟨i, _, rfl⟩ := ha
        change i₁ (u i) ∈ (maximalIdeal A).comap qA
        rw [hqA_max]
        exact hi₁_loc (u i) (hu_mem i)
      · exact hS_Q_mem a ha
    have hS_rad : (span (S : Set A)).radical = maximalIdeal A := by
      refine le_antisymm ?_ ?_
      · rw [← (maximalIdeal.isMaximal A).isPrime.radical]
        refine Ideal.radical_mono (span_le.mpr ?_)
        intro a ha
        rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact hS_jac ha
      · rw [hmA, z34 n, Ideal.map_sup]
        refine sup_le ?_ ?_
        · rw [Ideal.map_map, map_le_iff_le_comap]
          intro y hy
          change qA (i₂ y) ∈ (span (S : Set A)).radical
          rw [← hv_rad] at hy
          obtain ⟨m, hm⟩ := hy
          refine ⟨m, ?_⟩
          rw [← map_pow, ← map_pow]
          have hle : (span (Set.range v) ⊔ (Q ⊔ span {z13 V n p})).map (qA.comp i₂) ≤
              span (S : Set A) := by
            rw [Ideal.map_sup, Ideal.map_sup]
            refine sup_le ?_ (sup_le ?_ ?_)
            · rw [map_span, span_le]
              rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
              exact subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))))
            · rw [map_le_iff_le_comap]
              intro q hq
              rw [mem_comap, RingHom.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hq))]
              exact Ideal.zero_mem _
            · rw [map_span, span_le]
              rintro _ ⟨_, hmem, rfl⟩
              rw [Set.mem_singleton_iff] at hmem
              subst hmem
              exact subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          exact hle (mem_map_of_mem (qA.comp i₂) hm)
        · rw [map_span, span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          have hj_eq : z14 R j = i₁ (z14 V j) := (z20 (z13 V n) j).symm
          rw [hj_eq]
          have hy : z14 V j ∈ maximalIdeal R := z18 j
          rw [← hu_rad] at hy
          obtain ⟨m, hm⟩ := hy
          refine ⟨m, ?_⟩
          rw [← map_pow, ← map_pow]
          have hle : (span (Set.range u) ⊔ (P ⊔ span {z13 V n p})).map (qA.comp i₁) ≤
              span (S : Set A) := by
            rw [Ideal.map_sup, Ideal.map_sup]
            refine sup_le ?_ (sup_le ?_ ?_)
            · rw [map_span, span_le]
              rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
              exact subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
            · rw [map_le_iff_le_comap]
              intro a ha
              rw [mem_comap, RingHom.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ ha))]
              exact Ideal.zero_mem _
            · rw [map_span, span_le]
              rintro _ ⟨_, hmem, rfl⟩
              rw [Set.mem_singleton_iff] at hmem
              subst hmem
              change qA (i₁ (z13 V n p)) ∈ span (S : Set A)
              rw [hi₁_g]
              exact subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          exact hle (mem_map_of_mem (qA.comp i₁) hm)
    have hS_card : S.card ≤ r' + s' + 1 := by
      calc S.card
          ≤ (S_P ∪ S_Q).card + 1 := Finset.card_insert_le _ _
        _ ≤ (S_P.card + S_Q.card) + 1 := Nat.add_le_add_right (Finset.card_union_le S_P S_Q) 1
        _ ≤ ((Finset.univ : Finset (Fin r')).card + (Finset.univ : Finset (Fin s')).card) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ = r' + s' + 1 := by simp
    have hA_le := ringKrullDim_le_of_finset_radical_eq_maximalIdeal S hS_jac hS_rad hS_card
    have hcast : ((r' + s' + 1 : ℕ) : WithBot ℕ∞) + 1 =
        ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
      rw [hr, hs]
      push_cast
      ring
    rw [← hcast]
    exact add_le_add hA_le le_rfl

/-- **Stage 2b (Symmetric diagonal upper bound when `p ∉ P`)**:
If `z13 V n p ∉ P`, then
`ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`. -/
theorem unramified_diagDim_add_one_le_of_notMem_left
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (p : V) (hp : maximalIdeal V = span {p})
    (n : ℕ) (P Q : Ideal (z0 V n)) [P.IsPrime] [Q.IsPrime]
    (hpP : z13 V n p ∉ P) :
    let R := z0 V n
    let T := z0 R n
    let i₁ : R →+* T := z15 (z13 V n) n
    let i₂ : R →+* T := z13 R n
    ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
  classical
  intro R T i₁ i₂
  by_cases hpQ : z13 V n p ∈ Q
  · let I : Ideal T := P.map i₁ ⊔ Q.map i₂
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
    have hmA : maximalIdeal A = (maximalIdeal T).map qA := by
      rw [← hqA_max, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    have hg_mem : z13 V n p ∈ maximalIdeal R := z17 n (hp ▸ subset_span rfl)
    have hi₁_g : i₁ (z13 V n p) = i₂ (z13 V n p) := z19 (z13 V n) n p
    have hPg_ne : P ⊔ span {z13 V n p} ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        (sup_le (le_maximalIdeal ‹P.IsPrime›.ne_top) ((span_singleton_le_iff_mem _).mpr hg_mem))
    obtain ⟨r', u, hr', hu_mem, hu_rad⟩ := exists_param_lift_quot (P ⊔ span {z13 V n p}) hPg_ne
    obtain ⟨s, v, hs, hv_mem, hv_rad⟩ := exists_param_lift_quot Q ‹Q.IsPrime›.ne_top
    have hr : ringKrullDim (R ⧸ P) = ((r' + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← ringKrullDim_quotient_sup_singleton_succ p hp n P hpP, hr']
      push_cast
      rfl
    let S_P : Finset A := Finset.univ.image (fun i : Fin r' => qA (i₁ (u i)))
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
      · rw [hmA, z34 n, Ideal.map_sup]
        refine sup_le ?_ ?_
        · rw [Ideal.map_map, map_le_iff_le_comap]
          intro y hy
          change qA (i₂ y) ∈ (span (S : Set A)).radical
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
          have hj_eq : z14 R j = i₁ (z14 V j) := (z20 (z13 V n) j).symm
          rw [hj_eq]
          have hy : z14 V j ∈ maximalIdeal R := z18 j
          rw [← hu_rad] at hy
          obtain ⟨m, hm⟩ := hy
          refine ⟨m, ?_⟩
          rw [← map_pow, ← map_pow]
          have hle : (span (Set.range u) ⊔ (P ⊔ span {z13 V n p})).map (qA.comp i₁) ≤
              span (S : Set A) := by
            rw [Ideal.map_sup, Ideal.map_sup]
            refine sup_le ?_ (sup_le ?_ ?_)
            · rw [map_span, span_le]
              rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
              exact subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
            · rw [map_le_iff_le_comap]
              intro a ha
              rw [mem_comap, RingHom.comp_apply,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ ha))]
              exact Ideal.zero_mem _
            · rw [map_span, span_le]
              rintro _ ⟨_, hmem, rfl⟩
              rw [Set.mem_singleton_iff] at hmem
              subst hmem
              rw [RingHom.comp_apply, hi₁_g,
                Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hpQ))]
              exact Ideal.zero_mem _
          exact hle (mem_map_of_mem (qA.comp i₁) hm)
    have hS_card : S.card ≤ r' + s := by
      calc S.card
          ≤ S_P.card + S_Q.card := Finset.card_union_le S_P S_Q
        _ ≤ (Finset.univ : Finset (Fin r')).card + (Finset.univ : Finset (Fin s)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = r' + s := by simp
    have hA_le := ringKrullDim_le_of_finset_radical_eq_maximalIdeal S hS_jac hS_rad hS_card
    have hcast : ((r' + s : ℕ) : WithBot ℕ∞) + 1 = ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
      rw [hr, hs]
      push_cast
      ring
    rw [← hcast]
    exact add_le_add hA_le le_rfl
  · exact unramified_diagDim_add_one_le_of_notMem_right p hp n P Q hpQ

/-- **Stage 2 (Combined reusable diagonal upper bound)**:
Whenever `z13 V n p ∉ P ∨ z13 V n p ∉ Q`, the diagonal ring satisfies
`ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤ ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q)`. -/
theorem unramified_diagDim_add_one_le
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (p : V) (hp : maximalIdeal V = span {p})
    (n : ℕ) (P Q : Ideal (z0 V n)) [P.IsPrime] [Q.IsPrime]
    (hnot : z13 V n p ∉ P ∨ z13 V n p ∉ Q) :
    let R := z0 V n
    let T := z0 R n
    let i₁ : R →+* T := z15 (z13 V n) n
    let i₂ : R →+* T := z13 R n
    ringKrullDim (T ⧸ (P.map i₁ ⊔ Q.map i₂)) + 1 ≤
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) := by
  rcases hnot with hpP | hpQ
  · exact unramified_diagDim_add_one_le_of_notMem_left p hp n P Q hpP
  · exact unramified_diagDim_add_one_le_of_notMem_right p hp n P Q hpQ

/-- **Stage 3a (Unramified power-series vanishing)**:
Unconditional vanishing of `Module.intersectionMultiplicity` over `z0 V n` under strict
dimension inequality. -/
theorem unramified_powerSeries_vanishing
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] (p : V) (hp : maximalIdeal V = span {p})
    (n : ℕ) (P Q : Ideal (z0 V n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 V n))
    (hlt : ringKrullDim (z0 V n ⧸ P) + ringKrullDim (z0 V n ⧸ Q) < ringKrullDim (z0 V n)) :
    Module.intersectionMultiplicity (z0 V n) (z0 V n ⧸ P) (z0 V n ⧸ Q) = 0 := by
  by_cases hpQ : z13 V n p ∈ Q
  · by_cases hpP : z13 V n p ∈ P
    · exact unramified_vanishing_of_mem_both p hp n P Q hPQ hpP hpQ
    · have hQP : (Q ⊔ P).radical = maximalIdeal (z0 V n) := by rwa [sup_comm]
      have hlt' : ringKrullDim (z0 V n ⧸ Q) + ringKrullDim (z0 V n ⧸ P) <
          ringKrullDim (z0 V n) := by rwa [add_comm]
      rw [z72 (z0 V n ⧸ P) (z0 V n ⧸ Q)]
      exact unramified_vanishing_of_diagDim_add_one_le p hp n Q P hQP hpP hlt'
        (unramified_diagDim_add_one_le_of_notMem_right p hp n Q P hpP)
  · exact unramified_vanishing_of_diagDim_add_one_le p hp n P Q hPQ hpQ hlt
      (unramified_diagDim_add_one_le_of_notMem_right p hp n P Q hpQ)

private lemma cohen_unramified_structure
    (R : Type) [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hp_ne0 : (ringChar (ResidueField R) : R) ≠ 0)
    (hp_unram : (ringChar (ResidueField R) : R) ∉ maximalIdeal R ^ 2) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : IsAdicComplete (maximalIdeal V) V) (pV : V) (n : ℕ),
      maximalIdeal V = span {pV} ∧ Nonempty (z0 V n ≃+* R) := by
  classical
  let k := ResidueField R
  let p : ℕ := ringChar k
  have hp_ne : p ≠ 0 := fun h0 => hp_ne0 (by change (p : R) = 0; rw [h0, Nat.cast_zero])
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp_ne
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : CharP k p := ringChar.charP k
  have hp_max : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero k p
  obtain ⟨B, hBindep, hBspan⟩ := z153 k p
  let C : Type := z181 k p B
  have _ : IsDiscreteValuationRing C := z187 k p B hBindep hBspan
  have _ : IsAdicComplete (maximalIdeal C) C := z189 k p B hBindep hBspan
  have hmC : maximalIdeal C = span {(p : C)} := z188 k p B hBindep hBspan
  obtain ⟨phi, hphi_res_eq⟩ := z220 R p hp_max B hBindep hBspan
  have hphi_loc : ∀ c ∈ maximalIdeal C, phi c ∈ maximalIdeal R := by
    intro c hc
    rw [← residue_eq_zero_iff, hphi_res_eq c, ← RingHom.mem_ker, z194 k p B hBindep hBspan]
    exact hc
  let m := maximalIdeal R
  let V := CotangentSpace R
  let v : V := m.toCotangent ⟨(p : R), hp_max⟩
  have hv_ne : v ≠ 0 := fun h => hp_unram ((m.toCotangent_eq_zero ⟨(p : R), hp_max⟩).mp h)
  let W : Submodule k V := Submodule.span k {v}
  have _ : Module.Finite k V := by
    have _ : Module.Finite R V := Module.Finite.of_surjective m.toCotangent m.toCotangent_surjective
    exact Module.Finite.of_restrictScalars_finite R k V
  have hW_rank : Module.finrank k W = 1 := finrank_span_singleton hv_ne
  have hrank : Module.finrank k (V ⧸ W) + 1 = Module.finrank k V := by
    rw [← hW_rank]
    exact Submodule.finrank_quotient_add_finrank W
  have hV_rank : Module.finrank k V = m.spanFinrank :=
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R).symm
  let n : ℕ := Module.finrank k (V ⧸ W)
  let b := Module.finBasis k (V ⧸ W)
  have hlift : ∀ i : Fin n, ∃ y : m, W.mkQ (m.toCotangent y) = b i := fun i => by
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective W (b i)
    obtain ⟨y, hy⟩ := m.toCotangent_surjective u
    exact ⟨y, by rw [hy, hu]⟩
  let y : Fin n → m := fun i => (hlift i).choose
  have hy_eq : ∀ i : Fin n, W.mkQ (m.toCotangent (y i)) = b i := fun i => (hlift i).choose_spec
  let ys : Fin n → R := fun i => (y i : R)
  let J : Ideal R := span (insert (p : R) (Set.range ys))
  have hJm : J ≤ m := by
    rw [span_le]
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hp_max
    · exact (y i).2
  have hm_le_sup : m ≤ J ⊔ m ^ 2 := by
    intro a ha
    let u : V := m.toCotangent ⟨a, ha⟩
    have hu_repr : W.mkQ u = ∑ i : Fin n, b.repr (W.mkQ u) i • b i :=
      (b.sum_repr (W.mkQ u)).symm
    let r : Fin n → R := fun i => (residue_surjective (b.repr (W.mkQ u) i)).choose
    have hr : ∀ i : Fin n, residue R (r i) = b.repr (W.mkQ u) i :=
      fun i => (residue_surjective (b.repr (W.mkQ u) i)).choose_spec
    have hdiff_W : u - ∑ i : Fin n, r i • m.toCotangent (y i) ∈ W := by
      rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero, hu_repr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hy_eq i, ← hr i]
      have hsm : residue R (r i) • m.toCotangent (y i) = r i • m.toCotangent (y i) :=
        algebraMap_smul k (r i) (m.toCotangent (y i))
      rw [← hsm, LinearMap.map_smul]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff_W
    obtain ⟨r0, hr0⟩ := residue_surjective c
    have hcot0 : m.toCotangent (⟨a, ha⟩ - (r0 • ⟨(p : R), hp_max⟩ + ∑ i : Fin n, r i • y i)) = 0 := by
      rw [map_sub, map_add, map_sum, map_smul]
      have hcv : c • v = r0 • v := by rw [← hr0]; exact algebraMap_smul k r0 v
      have hsum : ∑ i : Fin n, m.toCotangent (r i • y i) =
          ∑ i : Fin n, r i • m.toCotangent (y i) :=
        Finset.sum_congr rfl fun i _ => map_smul _ _ _
      rw [hsum, ← hcv, hc]
      abel
    have hmem_sq : a - (r0 * (p : R) + ∑ i : Fin n, r i * ys i) ∈ m ^ 2 := by
      have h0 := (m.toCotangent_eq_zero _).mp hcot0
      simpa [ys, Submodule.coe_sum, smul_eq_mul] using h0
    have hmem_J : r0 * (p : R) + ∑ i : Fin n, r i * ys i ∈ J := by
      refine J.add_mem (J.mul_mem_left r0 (subset_span (Set.mem_insert _ _))) ?_
      exact J.sum_mem fun i _ =>
        J.mul_mem_left (r i) (subset_span (Set.mem_insert_of_mem (p : R) ⟨i, rfl⟩))
    have ha_eq : a = (r0 * (p : R) + ∑ i : Fin n, r i * ys i) +
        (a - (r0 * (p : R) + ∑ i : Fin n, r i * ys i)) := by ring
    rw [ha_eq]
    exact Submodule.add_mem_sup hmem_J hmem_sq
  have hm_eq_J : m = J := by
    have hm_le : m ≤ J ⊔ m • m := by simpa [pow_two, smul_eq_mul] using hm_le_sup
    exact le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot m.fg_of_isNoetherianRing
      (maximalIdeal_le_jacobson ⊥) hm_le) hJm
  let xs : Fin (n + 1) → R := Fin.cons (p : R) ys
  have hm_span : maximalIdeal R = span (Set.range xs) := by
    change m = _
    rw [hm_eq_J]
    dsimp only [J]
    congr 1
    ext z
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact Set.mem_insert _ _
      · intro j; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  obtain ⟨f, hf_C, hf_var, hf_loc⟩ := z24 phi hphi_loc n ys (fun i => (y i).2)
  have hf_res : Surjective ((residue R).comp f) := fun a => by
    obtain ⟨c, hc⟩ := z193 k p B hBindep hBspan a
    refine ⟨z13 C n c, ?_⟩
    dsimp only [RingHom.comp_apply]
    rw [hf_C c, hphi_res_eq c, hc]
  have hf_lift : ∀ i : Fin (n + 1), ∃ s ∈ maximalIdeal (z0 C n), f s = xs i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨z13 C n (p : C), ?_, ?_⟩
      · rw [z34 n]
        refine mem_sup_left (mem_map_of_mem _ ?_)
        rw [hmC]
        exact subset_span rfl
      · rw [hf_C, map_natCast]
        rfl
    · intro j
      refine ⟨z14 C j, ?_, hf_var j⟩
      rw [z34 n]
      exact mem_sup_right (subset_span ⟨j, rfl⟩)
  have hf_surj : Surjective f := z221 f hf_loc hf_res xs hm_span hf_lift
  have hC_dim : ringKrullDim C = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one C
  have hz_dim : ringKrullDim (z0 C n) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [z11 C n, hC_dim]
    push_cast
    rw [add_comm]
  have hR_dim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [((isRegularLocalRing_iff R).mp ‹IsRegularLocalRing R›).symm]
    have hd : m.spanFinrank = n + 1 := by omega
    rw [show (maximalIdeal R).spanFinrank = n + 1 from hd]
  have hf_ker : RingHom.ker f = ⊥ := by
    by_contra hne
    have hne_top : RingHom.ker f ≠ ⊤ := fun htop =>
      one_ne_zero (by
        have h1 : (1 : z0 C n) ∈ RingHom.ker f := htop.symm ▸ Submodule.mem_top
        rwa [RingHom.mem_ker, map_one] at h1)
    have hlt := z38 (I := RingHom.ker f) hne hne_top
    have heq := ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf_surj)
    rw [heq, hR_dim, hz_dim] at hlt
    exact lt_irrefl _ hlt
  exact ⟨C, inferInstance, inferInstance, ‹IsDiscreteValuationRing C›,
    ‹IsAdicComplete (maximalIdeal C) C›, (p : C), n, hmC,
    ⟨RingEquiv.ofBijective f ⟨(RingHom.injective_iff_ker_eq_bot f).mpr hf_ker, hf_surj⟩⟩⟩

/-- **Stage 3b (Complete unramified mixed-characteristic regular local ring vanishing)**:
Unramified mixed-characteristic branch of
`OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2`. -/
theorem unramified_complete_regularLocal_vanishing
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hp_ne0 : (ringChar (ResidueField S) : S) ≠ 0)
    (hp_unram : (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2)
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
  obtain ⟨V, _, _, _, _, pV, n, hpV, ⟨e⟩⟩ := cohen_unramified_structure S hp_ne0 hp_unram
  let P' : Ideal (z0 V n) := P.comap e.toRingHom
  let Q' : Ideal (z0 V n) := Q.comap e.toRingHom
  have _ : P'.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have _ : Q'.IsPrime := Ideal.IsPrime.comap e.toRingHom
  have hmax_comap : (maximalIdeal S).comap e.toRingHom = maximalIdeal (z0 V n) :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective)
  have hPQ' : (P' ⊔ Q').radical = maximalIdeal (z0 V n) := by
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
  have hdP : ringKrullDim (z0 V n ⧸ P') = ringKrullDim (S ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv P' P e hmapP.symm)
  have hdQ : ringKrullDim (z0 V n ⧸ Q') = ringKrullDim (S ⧸ Q) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv Q' Q e hmapQ.symm)
  have hdS : ringKrullDim (z0 V n) = ringKrullDim S :=
    ringKrullDim_eq_of_ringEquiv e
  have hlt' : ringKrullDim (z0 V n ⧸ P') + ringKrullDim (z0 V n ⧸ Q') <
      ringKrullDim (z0 V n) := by
    rw [hdP, hdQ, hdS]
    exact hlt
  have hchi : Module.intersectionMultiplicity (z0 V n) (z0 V n ⧸ P') (z0 V n ⧸ Q') = 0 :=
    unramified_powerSeries_vanishing pV hpV n P' Q' hPQ' hlt'
  rw [← z229 e P Q]
  exact hchi

/-- **Unified Non-Ramified Vanishing Theorem**:
Every complete non-ramified (equicharacteristic or unramified mixed-characteristic) regular local
ring `S` satisfies the vanishing statement of
`OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2`. -/
theorem nonramified_complete_regularLocal_vanishing
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hnonram : (ringChar (ResidueField S) : S) = 0 ∨
      (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  by_cases hp0 : (ringChar (ResidueField S) : S) = 0
  · exact equichar_complete_regularLocal_vanishing S hp0 P Q hfin hlt
  · exact unramified_complete_regularLocal_vanishing S hp0 (hnonram.resolve_left hp0)
      P Q hfin hlt

#print axioms unramified_vanishing_of_mem_both
#print axioms unramified_vanishing_of_diagDim_add_one_le
#print axioms unramified_diagDim_add_one_le_of_notMem_right
#print axioms unramified_diagDim_add_one_le_of_notMem_left
#print axioms unramified_diagDim_add_one_le
#print axioms unramified_powerSeries_vanishing
#print axioms unramified_complete_regularLocal_vanishing
#print axioms nonramified_complete_regularLocal_vanishing

end SerreHandoff
