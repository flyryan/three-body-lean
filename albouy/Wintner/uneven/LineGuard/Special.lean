module

public import LineGuard.Place
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Basic

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! Specializing a finite set of independent real parameters. -/

lemma specialize {S : Type} [CommRing S] (f : S →+* ℝ) (hf : Function.Injective f)
    (g : S →+* ZMod 67) :
    ∃ A : ValuationSubring ℝ, CharP (FieldAt A) 67 ∧
      ∀ x, g x = 0 → Over A (f x) 0 := by
  let b : S ≃+* f.range :=
    RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h=>hf (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  let : Fact (1 < (67:ℕ)) := ⟨by decide⟩
  let h : f.range →+* ZMod 67 := g.comp b.symm.toRingHom
  obtain ⟨A,_,ha⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A:=f.range) (RingHom.ker h) (RingHom.ker_ne_top h)
  have he : ∀ x, g x = 0 → Over A (f x) 0 := by
    intro x hx
    apply Over.from_nonunit
    apply ha
    refine ⟨b x,?_,rfl⟩
    change g (b.symm (b x)) = 0
    rw [b.symm_apply_apply,hx]
  refine ⟨A,?_,he⟩
  have h67 := he (67:ℕ) (by rw [map_natCast];exact CharP.cast_eq_zero _ 67)
  rw [map_natCast] at h67
  exact (CharP.charP_iff_prime_eq_zero (show Nat.Prime 67 by decide)).mpr
    ((Over.nat 67).unique h67)

theorem one_place : ∃ A : ValuationSubring ℝ, CharP (FieldAt A) 67 := by
  obtain ⟨A,h,-⟩ := specialize (Int.castRingHom ℝ) (fun _ _ h=>Int.cast_injective h)
    (Int.castRingHom (ZMod 67))
  exact ⟨A,h⟩

open MvPolynomial in
theorem prescribe {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℚ x)
    (y : ι → ℕ) :
    ∃ A : ValuationSubring ℝ, CharP (FieldAt A) 67 ∧ ∀ i, Over A (x i) (y i) := by
  have hi : AlgebraicIndependent ℤ x :=
    hx.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  obtain ⟨A,hA,ha⟩ := specialize (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom hi
    (aeval (fun i=> (y i : ZMod 67))).toRingHom
  refine ⟨A,hA,fun i=>?_⟩
  have h := ha (X i - (y i : MvPolynomial ι ℤ)) (by simp)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, aeval_X, map_natCast] at h
  simpa only [sub_add_cancel,zero_add] using h.add (Over.nat (y i))

end LineGuard
