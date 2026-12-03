import FiniteFreeResolution
import PrincipalOfStablyFree
import gemini_invertible_check
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.LocalProperties.Projective

namespace SerreHandoff

/-- Finite projective resolutions, matching `HasFiniteProjRes` in the project reduction. -/
def HasFiniteProjRes (R : Type) [CommRing R] :
    ℕ → ∀ (N : Type) [AddCommGroup N] [Module R N], Prop
  | 0, N, _, _ => Module.Finite R N ∧ Module.Projective R N
  | n + 1, N, _, _ =>
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P),
        Module.Finite R P ∧ Module.Projective R P ∧
        ∃ (f : P →ₗ[R] N), Function.Surjective f ∧ HasFiniteProjRes R n (LinearMap.ker f)

/-- Over a local ring, a finite projective resolution gives a finite free resolution. -/
theorem finiteFreeRes_of_hasFiniteProjRes (S : Type) [CommRing S] [IsLocalRing S]
    {n : ℕ} {M : Type} [AddCommGroup M] [Module S M]
    (h : HasFiniteProjRes S n M) : FiniteFreeRes S n M := by
  induction n generalizing M with
  | zero =>
    obtain ⟨hfin, hproj⟩ := h
    have : Module.Flat S M := Module.Flat.of_projective
    exact ⟨hfin, Module.free_of_flat_of_isLocalRing⟩
  | succ n ih =>
    obtain ⟨P, _, _, hfin, hproj, f, hf, hK⟩ := h
    have : Module.Flat S P := Module.Flat.of_projective
    exact ⟨P, inferInstance, inferInstance, hfin, Module.free_of_flat_of_isLocalRing, f, hf, ih hK⟩

/-- `FiniteFreeRes` is preserved under linear equivalence. -/
theorem finiteFreeRes_of_equiv {A : Type} [CommRing A] {n : ℕ}
    {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (hM : FiniteFreeRes A n M) : FiniteFreeRes A n N := by
  cases n with
  | zero =>
    obtain ⟨hfin, hfree⟩ := hM
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ m =>
    obtain ⟨F, _, _, hfin, hfree, f, hf, hK⟩ := hM
    have hf' : Function.Surjective (e.toLinearMap.comp f) := e.surjective.comp hf
    have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
      ext x
      simp [LinearMap.mem_ker]
    refine ⟨F, inferInstance, inferInstance, hfin, hfree, e.toLinearMap.comp f, hf', ?_⟩
    exact finiteFreeRes_of_equiv (LinearEquiv.ofEq _ _ hker.symm) hK

/-- Localization preserves finite free resolutions. -/
theorem finiteFreeRes_localizedModule (S : Type) [CommRing S] (T : Submonoid S)
    {n : ℕ} {M : Type} [AddCommGroup M] [Module S M]
    (h : FiniteFreeRes S n M) :
    FiniteFreeRes (Localization T) n (LocalizedModule T M) := by
  induction n generalizing M with
  | zero =>
    obtain ⟨hfin, hfree⟩ := h
    exact ⟨inferInstance, Module.free_of_isLocalizedModule T (LocalizedModule.mkLinearMap T M)⟩
  | succ n ih =>
    obtain ⟨F, _, _, hfin, hfree, f, hf, hK⟩ := h
    have hfree' : Module.Free (Localization T) (LocalizedModule T F) :=
      Module.free_of_isLocalizedModule T (LocalizedModule.mkLinearMap T F)
    let f' : LocalizedModule T F →ₗ[Localization T] LocalizedModule T M :=
      LocalizedModule.map T f
    have hf' : Function.Surjective f' := LocalizedModule.map_surjective T f hf
    let e_loc : LocalizedModule T (LinearMap.ker f) ≃ₗ[Localization T]
        Submodule.localized' (Localization T) T (LocalizedModule.mkLinearMap T F) (LinearMap.ker f) :=
      (IsLocalizedModule.linearEquiv T
        (LocalizedModule.mkLinearMap T (LinearMap.ker f))
        (Submodule.toLocalized' (Localization T) T (LocalizedModule.mkLinearMap T F)
          (LinearMap.ker f))).extendScalarsOfIsLocalization T (Localization T)
    let e_sub : Submodule.localized' (Localization T) T
          (LocalizedModule.mkLinearMap T F) (LinearMap.ker f) ≃ₗ[Localization T]
        LinearMap.ker f' :=
      LinearEquiv.ofEq _ _ (LinearMap.localized'_ker_eq_ker_localizedMap
        (Localization T) T (LocalizedModule.mkLinearMap T F) (LocalizedModule.mkLinearMap T M) f)
    refine ⟨LocalizedModule T F, inferInstance, inferInstance, inferInstance, hfree', f', hf', ?_⟩
    exact finiteFreeRes_of_equiv (e_loc.trans e_sub) (ih hK)

/-- A finite free resolution of an ideal `P` over `S` localizes to a finite free resolution of
`P.map (algebraMap S (Localization.Away x))` over `Localization.Away x`. -/
theorem finiteFreeRes_idealMap_away (S : Type) [CommRing S] (x : S)
    {n : ℕ} (P : Ideal S) (h : FiniteFreeRes S n P) :
    FiniteFreeRes (Localization.Away x) n (P.map (algebraMap S (Localization.Away x))) := by
  have hloc := finiteFreeRes_localizedModule S (.powers x) h
  let e : LocalizedModule (.powers x) P ≃ₗ[Localization.Away x]
      P.map (algebraMap S (Localization.Away x)) :=
    (IsLocalizedModule.linearEquiv (.powers x)
      (LocalizedModule.mkLinearMap (.powers x) P)
      (Algebra.idealMap (Localization.Away x) P)).extendScalarsOfIsLocalization
        (.powers x) (Localization.Away x)
  exact finiteFreeRes_of_equiv e hloc

/-- Nagata / Auslander–Buchsbaum assembly for a height-1 prime ideal `P` over a Noetherian local
domain `S` with a prime element `x`, finite projective resolution of `P`, and local UFD outside `x`. -/
theorem isPrincipal_of_height_eq_one_of_finiteProjRes_and_local_ufd
    (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    {x : S} (hx : Prime x)
    (P : Ideal S) [P.IsPrime] (hP : P.height = 1)
    (hres : ∃ n : ℕ, HasFiniteProjRes S n P)
    (hufd : ∀ (p : Ideal S) [p.IsPrime], x ∉ p →
      UniqueFactorizationMonoid (Localization.AtPrime p)) :
    P.IsPrincipal := by
  by_cases hxP : x ∈ P
  · exact ⟨x, P.eq_span_singleton_of_height_eq_one hP hxP hx⟩
  · let A := Localization.Away x
    let I : Ideal A := P.map (algebraMap S A)
    have : IsNoetherianRing A := IsLocalization.isNoetherianRing (.powers x) A inferInstance
    have : Module.Invertible A I :=
      invertible_map_away_of_height_eq_one hx.ne_zero P hP hxP hufd
    obtain ⟨n, hn⟩ := hres
    have hffr : FiniteFreeRes A n I :=
      finiteFreeRes_idealMap_away S x P (finiteFreeRes_of_hasFiniteProjRes S hn)
    have : Module.IsStablyFree A I := stablyFree_of_finiteFreeRes A n I hffr
    have hI_prin : I.IsPrincipal := principal_of_stablyFree_invertible_ideal I
    exact P.isPrincipal_of_isPrincipal_localizationAway_of_prime hx hxP hI_prin

/-- Full UFD induction step from a prime element `x`, finite projective resolutions of height-1
primes, and UFD localizations at primes avoiding `x`. -/
theorem ufd_of_prime_and_finiteProjRes_and_local_ufd
    (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    {x : S} (hx : Prime x)
    (hres : ∀ (P : Ideal S) [P.IsPrime], P.height = 1 → ∃ n : ℕ, HasFiniteProjRes S n P)
    (hufd : ∀ (p : Ideal S) [p.IsPrime], x ∉ p →
      UniqueFactorizationMonoid (Localization.AtPrime p)) :
    UniqueFactorizationMonoid S :=
  UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    (fun P _ hP =>
      isPrincipal_of_height_eq_one_of_finiteProjRes_and_local_ufd S hx P hP (hres P hP) hufd)

#print axioms finiteFreeRes_of_hasFiniteProjRes
#print axioms finiteFreeRes_localizedModule
#print axioms finiteFreeRes_idealMap_away
#print axioms isPrincipal_of_height_eq_one_of_finiteProjRes_and_local_ufd
#print axioms ufd_of_prime_and_finiteProjRes_and_local_ufd

end SerreHandoff
