import IsoOrderWeight

/-! The zero order and the possible exception at 1+4c=0. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


def force (D : R → R) (w c κ x : R) :=
  let U:=weight D w 2 x
  let V:=weight D w 3 U
  obstruction w c κ x U V (D w)

def balance (D : R → R) (w c κ x : R) : Prop :=
  (1+4*c)^2*x^7=4*(w^2*(force D w c κ x)^2)

lemma at_zero {w c κ : R} (p : φ w=0) (q : φ (D w)=1) :
    φ (force D w c κ x) = 8*φ (10+κ)*(φ x)^2 := by
  simp [force,obstruction,weight,p,q,map_ofNat]
  ring

lemma residual [IsDomain R] [CharZero K] {w c κ : R} (nw : w≠0)
    (p : φ w=0) (q : φ (D w)=1) (l : φ (1+4*c)=0 → 1+4*c=0)
    (k : φ (10+κ)≠0) (e : balance D w c κ x) : φ x=0 := by
  by_contra h
  unfold balance at e
  have b:=congrArg φ e
  rw [map_mul,map_pow,map_pow,map_mul,map_mul,map_pow,p] at b
  have g : φ (1+4*c)=0:=by
    by_contra z
    exact (mul_ne_zero (pow_ne_zero 2 z) (pow_ne_zero 7 h)) (b.trans (by ring))
  have a : force D w c κ x≠0:=by
    intro y
    have r:=at_zero (c:=c) (κ:=κ) (x:=x) p q
    rw [y,map_zero] at r
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (8:K)≠0) k) (pow_ne_zero 2 h)) r.symm
  have four : (4:R)≠0:=by
    intro u
    have v:=congrArg φ u
    norm_num [map_ofNat] at v
  exact (mul_ne_zero four (mul_ne_zero (pow_ne_zero 2 nw) (pow_ne_zero 2 a)))
    (e.symm.trans (by rw [l g];ring))

end
end Three.IsoOrder
