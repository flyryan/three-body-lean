import PlanarGapAverage

/-! The force term survives exactly, while the energy term disappears. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {E : Type*} [Field E] {σ : Fin 3 → E →+* E} {x y t : E} {D : E → E}
    {ρ : Fin 3 → E} {K : Type*} [Field K] {φ : K[X] →+* E}
variable [CharZero E] {q : Coordinates E} {n g : E} {a b κ : Fin 3 → E}
    (A : Action φ q.stream q.t ρ) (u : Geometry q a b ρ κ) (fr : (q.jet n g).Free q.stream)
include A u fr


omit [CharZero E] in
lemma side (i : Fin 3) : signed A.σ i (κ i*(q.jet n g).force (a i) (b i)/(ρ i)^3) := by
  intro j
  rw [map_div₀,map_pow,A.reverse,map_mul,A.preserve (q.still (u.ck i)),
    A.respect fr (q.still (u.ca i)) (q.still (u.cb i))]
  split
  · rw [show (-ρ i)^3= -((ρ i)^3) by ring,div_neg]
  · rfl

lemma force : average A.σ (source q a b ρ κ n g)=source q a b ρ κ n g := by
  rw [source,tri,add,add,exact_sign (side A u fr 0),
    exact_sign (side A u fr 1),exact_sign (side A u fr 2)]

omit u [CharZero E] in
lemma energy (r : q.stream x=0) :
    average A.σ (2*x*(q.c*q.pd g-q.t*q.ps g))=0 := by
  apply invisible
  intro j
  apply Parity.vanish
  intro i
  let k := q.jet n g
  have ds := (q.law.neg k.gd).trans (by rw [fr.dgd,neg_zero])
  change A.σ i (2*x*(k.c*k.gd-k.t*k.gs))=_
  rw [map_mul,map_mul,map_ofNat,A.preserve r,map_sub,map_mul,map_mul,
    A.along fr.dc fr.dt,A.preserve fr.dgd,A.preserve fr.dt,A.along fr.dgs ds]
  rfl

end
end Three.PlanarGap
