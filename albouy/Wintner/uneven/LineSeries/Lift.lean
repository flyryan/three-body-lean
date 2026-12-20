module

public import LineSeries.TwoScales
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open Polynomial
variable [CommRing R]

namespace Bi

variable [CommRing S]

lemma hom_eq {f g : Bi R →+* S} (hc : ∀ r:R, f (base r)=g (base r))
    (ha : f A=g A) (he : f E=g E) : f=g := by
  have h : f.comp C=g.comp C :=
    Polynomial.ringHom_ext (fun r=>hc r) he
  exact Polynomial.ringHom_ext (fun p=>DFunLike.congr_fun h p) ha

def plug (a e : R) := subst (RingHom.id R) a e

lemma plug_base (a e r : R) : plug a e (base r)=r := sub_base (RingHom.id R) a e r
lemma plug_A (a e : R) : plug a e A=a := sub_A ..
lemma plug_E (a e : R) : plug a e E=e := sub_E ..

lemma commutes (f : R →+* S) (a e : R) (x : Bi R) :
    plug (f a) (f e) (reduce f x) = f (plug a e x) := by
  have u : (plug (f a) (f e)).comp (reduce f)=f.comp (plug a e) := by
    apply hom_eq
    · intro r
      simp only [RingHom.comp_apply,red_base,plug_base]
    · simp only [RingHom.comp_apply,red_A,plug_A]
    · simp only [RingHom.comp_apply,red_E,plug_E]
  exact DFunLike.congr_fun u x

theorem lifts (f : R →+* S) (hf : Function.Surjective f) (a e u : R)
    {Y : Bi S} (h : plug (f a) (f e) Y=f u) :
    ∃ P : Bi R, plug a e P=u ∧ reduce f P=Y := by
  have h₁ : Function.Surjective (mapRingHom f) := Polynomial.map_surjective f hf
  have h₂ : Function.Surjective (reduce f) := Polynomial.map_surjective _ h₁
  obtain ⟨P,rfl⟩:=h₂ Y
  rw [commutes] at h
  refine ⟨P+base (u-plug a e P),?_,?_⟩
  · rw [map_add,plug_base,add_sub_cancel]
  · rw [map_add,red_base,map_sub,h,sub_self,map_zero,add_zero]

theorem vanish [IsDomain R] [IsDomain S] (f : R →+* S) {a e : R}
    (ha : a≠0) (he : e≠0) {x : Bi R} {Y : Bi S}
    (div : E^3 * A^n ∣ x) (phys : plug a e x=0)
    (red : reduce f x= E^3 * A^n * Y) :
    plug (f a) (f e) Y=0 := by
  obtain ⟨p,rfl⟩:=div
  simp only [map_mul,map_pow,plug_E,plug_A] at phys
  have v := (mul_eq_zero.mp phys).resolve_left (mul_ne_zero (pow_ne_zero 3 he) (pow_ne_zero n ha))
  simp only [map_mul,map_pow,red_E,red_A] at red
  have b := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 E_ne) (pow_ne_zero n A_ne)) red
  rw [←b,commutes,v,map_zero]
end Bi

end LineSeries
