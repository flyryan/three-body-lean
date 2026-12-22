import SpinChartVelocity

/-! Explicit regularity assumptions for the normalized energy and the two force components. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}


structure Weights (P : Body K) (B : Subring K) (ι : K →+* L)
    (S : Subring L) (s b d z a : L) : Prop where
  bn : b≠0
  drift : d=z*b^2
  accel : d=s*a
  sc : s∈S
  vel : b∈S
  zpos : z∈S
  constants : ∀ x∈B, ι x∈S
  px : s*ι P.x∈S
  pr : s*ι P.r∈S
  py : s*ι P.y∈S
  pd : s*ι P.d∈S
  energy : b^2*ι P.speed∈S
  force₁ : a*ι P.fx∈S
  force₂ : a*ι P.fr∈S

lemma weighted (g : UV L →+* F) (m : s*ι u∈S) :
    pos g s*point ι g u∈target g S := by
  have t := old g m
  rw [map_mul] at t
  exact t

variable (r : Weights P B ι S s b d z a)
include r

lemma Weights.cross (g : UV L →+* F) : crossW P s ι g∈target g S :=
  (target g S).sub_mem ((target g S).mul_mem (weighted g r.pr) (new_u _ _))
    ((target g S).mul_mem (weighted g r.px) (new_v _ _))

lemma Weights.angle (g : UV L →+* F) (m : w∈B) : dotW P w s b ι g∈target g S :=
  (target g S).add_mem ((target g S).add_mem
    ((target g S).mul_mem (weighted g r.py) (new_u _ _))
    ((target g S).mul_mem (weighted g r.pd) (new_v _ _)))
    ((target g S).mul_mem ((target g S).mul_mem (old g r.sc) (old g r.vel))
      (old g (r.constants _ m)))

end
end Three.Charted
