import IsoOrderOrders

/-! The apparent cancellation in a nonreal residue leaves exactly a double zero. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


lemma start {w c z t y l : R} (d : Law D) (p : φ w=0) (q : φ (D w)=1)
    (s : D t=0) (f : D z=w*(y-c*z)) (r : w*l=y-(1+c)*z)
    (u : φ (w^2+t^2+z^2)=0) :
    Lead D φ 2 (w^2+t^2+z^2) (φ (1-t^2)) := by
  have v : D (w^2+t^2+z^2)=(1+1)*w*(D w+z*(y-c*z)):=by
    simp only [sq,d.add,prodD d,s,f]
    ring
  have m:=congrArg φ r
  simp only [map_mul,map_add,map_sub,map_one,p,zero_mul] at m
  have g : φ y=(1+φ c)*φ z:=sub_eq_zero.mp m.symm
  rw [map_add,map_add,map_pow,p,zero_pow (by decide : 2≠0),zero_add,map_pow,map_pow] at u
  refine ⟨?_,?_,?_⟩
  · rw [map_add,map_add,map_pow,p,zero_pow (by decide : 2≠0),zero_add,map_pow,map_pow,u]
  · rw [v,map_mul,map_mul,p,mul_zero,zero_mul]
  change φ (D (D (w^2+t^2+z^2)))=_
  rw [v,prodD d,prodD d ((1:R)+1) w]
  simp only [map_mul,map_add,map_pow,map_sub,map_one,p,q,g]
  push_cast
  linear_combination 2*u

end
end Three.IsoOrder
