import gemini_dim_check

open IsLocalRing

theorem small_complementary_pair (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hd : (maximalIdeal S).spanFinrank < 4)
    (hs : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S) :
    P.height < 2 ∨ Q.height < 2 := by
  by_contra! h
  have bound (I : Ideal S) [I.IsPrime] (hi : 2 ≤ I.height) :
      ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S :=
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr hi)).trans
      (ringKrullDim_quotient_add_height_le I)
  obtain ⟨p, hp⟩ := exists_nat_ringKrullDim_quotient P
  obtain ⟨q, hq⟩ := exists_nat_ringKrullDim_quotient Q
  have ha := bound P h.1
  have hb := bound Q h.2
  rw [hp, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at ha
  rw [hq, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at hb
  rw [hp, hq, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at hs
  norm_cast at ha hb hs
  omega

#print axioms small_complementary_pair
#print axioms dim_ge_four_of_ufd

theorem height_one_of_small_nonprincipal_pair (S : Type) [CommRing S] [IsRegularLocalRing S]
    [IsDomain S] (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hp : ¬ P.IsPrincipal) (hq : ¬ Q.IsPrincipal)
    (hd : (maximalIdeal S).spanFinrank < 4)
    (hs : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S) :
    P.height = 1 ∨ Q.height = 1 := by
  have one (I : Ideal S) [I.IsPrime] (hn : ¬ I.IsPrincipal) (hh : I.height < 2) :
      I.height = 1 := by
    have hz : I.height ≠ 0 := Ideal.height_eq_zero_iff_eq_bot.not.mpr
      (fun e => hn (e ▸ bot_isPrincipal))
    cases e : I.height with
    | top => simp [e] at hh
    | coe n =>
      rw [e] at hz hh
      norm_cast at hz hh ⊢
      omega
  exact (small_complementary_pair S P Q hd hs).imp (one P hp) (one Q hq)

#print axioms height_one_of_small_nonprincipal_pair
