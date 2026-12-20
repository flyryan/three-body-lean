import PrimitiveObstruction

/-! A normalized cofactor with the indicated primitive has zero projection at that distance. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}
variable (M : P.Model ι.range)
include M


theorem vanish (s : Branch.Roots M.cart P.ρ σ)
    (e : Coefficient P ι.range x) (a : HasIntegral P ι.range (part σ i x)) :
    part σ i x=0 := by
  have t := constant M s e a
  obtain ⟨F,G,H,f,n,g,k⟩ := a
  obtain ⟨z,w,r,u,v,D,l,b⟩ := usable M n i
  obtain ⟨y,d⟩ := specialize M f g k l b r
  obtain ⟨h,p,m⟩ := select M l b s w d
  have j := obstruction (edge M l u v) (r:=P.ρ i) (M.sq i) (b _ t)
    (a:=h) (by rw [p];rfl) (ratios M l b m)
  exact (mul_eq_zero.mp j).resolve_left (M.good.nr i)

end
end Three.Primitive
