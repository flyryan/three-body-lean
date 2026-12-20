module

public import LineSeries.Factors
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Prime.Lemmas

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open Polynomial
variable [CommRing R]

/-! Keep the scales independent before specializing either one. -/
abbrev Bi (R : Type) [CommRing R] := Polynomial (Polynomial R)

namespace Bi
def base : R →+* Bi R := C.comp C
def E : Bi R := C X
def A : Bi R := X
def subst [CommRing S] (f : R →+* S) (a e : S) : Bi R →+* S :=
  eval₂RingHom (eval₂RingHom f e) a
def reduce [CommRing S] (f : R →+* S) : Bi R →+* Bi S :=
  mapRingHom (mapRingHom f)

variable [CommRing S] (f : R →+* S) (a e : S)

lemma sub_base (r : R) : subst f a e (base r)=f r := by
  change eval₂ (eval₂RingHom f e) a (C (C r))=_
  rw [eval₂_C]
  exact eval₂_C f e

lemma sub_E : subst f a e E=e := by
  change eval₂ (eval₂RingHom f e) a (C X)=_
  rw [eval₂_C]
  exact eval₂_X f e

lemma sub_A : subst f a e A=a := eval₂_X (eval₂RingHom f e) a

lemma red_base (r : R) : reduce f (base r)=base (f r) := by
  change Polynomial.map (mapRingHom f) (C (C r))=C (C (f r))
  rw [map_C]
  exact congrArg C (map_C (a:=r) f)

lemma red_E : reduce f E=E := by
  change Polynomial.map (mapRingHom f) (C X)=C X
  rw [map_C]
  exact congrArg C (map_X f)

lemma red_A : reduce f A=A := map_X _

lemma E_ne [Nontrivial R] : (E : Bi R)≠0 := C_ne_zero.mpr X_ne_zero
lemma A_ne [Nontrivial R] : (A : Bi R)≠0 := X_ne_zero

lemma both [IsDomain R] {v : Bi R} (h : E^3 ∣ v) (g : A^n ∣ v) : E^3 * A^n ∣ v := by
  obtain ⟨w,rfl⟩:=h
  have z : ¬(A : Bi R) ∣ E := by
    rw [A,E,X_dvd_iff,coeff_C_zero]
    exact X_ne_zero
  have ap : Prime (A : Bi R) := prime_X
  have hu := ap.pow_dvd_of_dvd_mul_left n (fun h=>z (ap.dvd_of_dvd_pow h)) g
  exact mul_dvd_mul_left _ hu
end Bi

variable {d : Seed (Bi R)} {T : Vec (Bi R)} {flat : Prop}

theorem factors [IsDomain R] (o : Order d Bi.E T flat) (b : d.a=Bi.A)
    (h : 4≤n) (k : ℕ) (p : k=1 ∨ (k=2 ∧ n%2=0 ∧ d.U=0)) :
    Bi.E^3 * Bi.A^k ∣ output d n := by
  apply Bi.both (o.cube n)
  rw [←b]
  rcases p with rfl|⟨rfl,u,v⟩
  · rw [pow_one]
    exact simple d h
  · exact double v h u

end LineSeries
