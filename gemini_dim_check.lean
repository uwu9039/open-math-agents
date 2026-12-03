import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

open IsLocalRing

/-!
Gemini Round 1 independent verification file for `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg`
(`R1.H4.R1.H2.R1`, complementary-dimension branch).
-/

-- 1. Gap check: Mathlib v4.33.1 does not synthesize `IsDomain` or `UniqueFactorizationMonoid`
--    from `IsRegularLocalRing` alone.
example (R : Type*) [CommRing R] [IsRegularLocalRing R] : True := by
  fail_if_success have : IsDomain R := inferInstance
  fail_if_success have : UniqueFactorizationMonoid R := inferInstance
  trivial

-- 2. Exclude height 0 and height 1 for a nonprincipal prime ideal assuming `IsDomain` and `UFD`.
theorem two_le_height_of_not_isPrincipal {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (P : Ideal R) [P.IsPrime] (hP : ¬ P.IsPrincipal) :
    (2 : ℕ∞) ≤ P.height := by
  have hne_bot : P ≠ ⊥ := fun h => hP (h ▸ bot_isPrincipal)
  have hne0 : P.height ≠ 0 := Ideal.height_eq_zero_iff_eq_bot.not.mpr hne_bot
  have hne1 : P.height ≠ 1 := fun h =>
    hP (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h)
  cases hh : P.height with
  | top => exact le_top
  | coe n =>
    rw [hh] at hne0 hne1
    norm_cast at hne0 hne1 ⊢
    omega

-- 3. Quotient ring Krull dimension inequality: `dim (R / P) + ht(P) ≤ dim R`.
theorem ringKrullDim_quotient_add_height_le {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] :
    ringKrullDim (R ⧸ P) + (P.height : WithBot ℕ∞) ≤ ringKrullDim R := by
  let p : PrimeSpectrum R := ⟨P, ‹P.IsPrime›⟩
  have : Nonempty (PrimeSpectrum R) := ⟨p⟩
  have hset : PrimeSpectrum.zeroLocus (R := R) P = Set.Ici p := by
    ext q
    simp [p, PrimeSpectrum.mem_zeroLocus]
    rfl
  have hquot : ringKrullDim (R ⧸ P) = (Order.coheight p : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient P,
      Order.krullDim_eq_of_orderIso (OrderIso.setCongr _ _ hset),
      ← Order.coheight_eq_krullDim_Ici p]
  have hht : P.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
  rw [hquot, hht, ← WithBot.coe_add, add_comm, ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a : PrimeSpectrum R => Order.height a + Order.coheight a) p)

-- 4. Codimension >= 2 inequality in `WithBot ℕ∞`.
theorem ringKrullDim_quotient_add_two_le {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (P : Ideal R) [P.IsPrime] (hP : ¬ P.IsPrincipal) :
    ringKrullDim (R ⧸ P) + 2 ≤ ringKrullDim R := by
  have h2 : (2 : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr (two_le_height_of_not_isPrincipal P hP)
  exact (add_le_add le_rfl h2).trans (ringKrullDim_quotient_add_height_le P)

-- 5. Type conversion (`WithBot ℕ∞` → `ℕ`) and `4 ≤ dim S` corollary under `H2` + `IsDomain` + `UFD`.
theorem exists_nat_ringKrullDim_quotient {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (P : Ideal R) [P.IsPrime] :
    ∃ p : ℕ, ringKrullDim (R ⧸ P) = (p : WithBot ℕ∞) := by
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr ‹P.IsPrime›.ne_top
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := ringKrullDim_nonneg_of_nontrivial
  have hle : ringKrullDim (R ⧸ P) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
    refine (ringKrullDim_quotient_le P).trans ?_
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
  cases h : ringKrullDim (R ⧸ P) with
  | bot =>
    rw [h] at hnonneg
    simp at hnonneg
  | coe a =>
    rw [h] at hle
    cases a with
    | top =>
      have htop : (⊤ : ℕ∞) ≤ ((maximalIdeal R).spanFinrank : ℕ∞) := WithBot.coe_le_coe.mp hle
      exact absurd htop (by simp)
    | coe p => exact ⟨p, rfl⟩

theorem dim_ge_four_of_ufd
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsDomain S] [UniqueFactorizationMonoid S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hP : ¬ P.IsPrincipal) (hQ : ¬ Q.IsPrincipal)
    (hdim : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S) :
    4 ≤ (maximalIdeal S).spanFinrank ∧ (4 : WithBot ℕ∞) ≤ ringKrullDim S := by
  obtain ⟨p, hp_eq⟩ := exists_nat_ringKrullDim_quotient P
  obtain ⟨q, hq_eq⟩ := exists_nat_ringKrullDim_quotient Q
  let d : ℕ := (maximalIdeal S).spanFinrank
  have hd_eq : ringKrullDim S = (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hp2 : ringKrullDim (S ⧸ P) + 2 ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_two_le P hP
  have hq2 : ringKrullDim (S ⧸ Q) + 2 ≤ ringKrullDim S :=
    ringKrullDim_quotient_add_two_le Q hQ
  rw [hp_eq, hd_eq] at hp2
  rw [hq_eq, hd_eq] at hq2
  rw [hp_eq, hq_eq, hd_eq] at hdim
  have hp2_nat : p + 2 ≤ d := by exact_mod_cast hp2
  have hq2_nat : q + 2 ≤ d := by exact_mod_cast hq2
  have hsum_nat : p + q = d := by exact_mod_cast hdim
  have hd4 : 4 ≤ d := by omega
  refine ⟨hd4, ?_⟩
  rw [hd_eq]
  exact_mod_cast hd4
