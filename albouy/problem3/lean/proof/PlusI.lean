import ImaginaryAxis
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Elementary real and imaginary parts over a commutative ring. -/
namespace Three
noncomputable section

abbrev PlusI (R : Type) [CommRing R] := QuadraticAlgebra R (-1) 0

namespace PlusI
open QuadraticAlgebra
variable {R S : Type} [CommRing R] [CommRing S]

def inc (R : Type) [CommRing R] : R →+* PlusI R := algebraMap R _
def j (R : Type) [CommRing R] : PlusI R := ⟨0,1⟩

@[simp] lemma real_inc (a : R) : (inc R a).re=a := rfl
@[simp] lemma imag_inc (a : R) : (inc R a).im=0 := rfl
@[simp] lemma real_j : (j R).re=0 := rfl
@[simp] lemma imag_j : (j R).im=1 := rfl

lemma injective (R : Type) [CommRing R] : Function.Injective (inc R) :=
  fun _ _ h => congrArg re h

lemma jj (R : Type) [CommRing R] : j R*j R= -1 := by
  ext <;> simp

lemma j_sq (R : Type) [CommRing R] : (j R)^2= -1 := by rw [pow_two,jj]

lemma pieces (x : PlusI R) : inc R x.re+inc R x.im*j R=x := by
  ext <;> simp

lemma piece_zero {x y : R} : inc R x+inc R y*j R=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg re h,by simpa using congrArg im h⟩
  · rintro ⟨rfl,rfl⟩;simp

def across (f : R →+* S) : PlusI R →+* PlusI S where
  toFun z := ⟨f z.re,f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y;ext <;> simp
  map_mul' := by intro x y;ext <;> simp

lemma across_inc (f : R →+* S) (x : R) : across f (inc R x)=inc S (f x) := by
  ext <;> simp [across]
lemma across_j (f : R →+* S) : across f (j R)=j S := by
  ext <;> simp [across]

lemma star_inc (x : R) : star (inc R x)=inc R x := by
  ext <;> simp [re_star,im_star]
lemma star_j (R : Type) [CommRing R] : star (j R)= -j R := by
  ext <;> simp [re_star,im_star]

lemma norm_mul (z : PlusI R) : inc R z.norm=z*star z :=
  algebraMap_norm_eq_mul_star _
lemma norm_real (x : R) : (inc R x).norm=x^2 := norm_algebraMap _
lemma norm_ne_zero [IsDomain (PlusI R)] {z : PlusI R} (n : z≠0) : z.norm≠0 := by
  intro e
  have h := norm_mul z
  rw [e,map_zero] at h
  exact (mul_ne_zero n (star_ne_zero.mpr n)) h.symm

end PlusI
end
end Three
