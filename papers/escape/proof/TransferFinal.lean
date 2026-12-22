import TransferSquare

/-! The remaining angular term has zero projection at all three forces. -/
namespace Three.Transfer
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity SquareClasses
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {σ : Fin 3 → K →+* K} {g y b a n u : E} {w e : K} {i j : Fin 3}
    (h : P.PlanarChart ι.range φ q) (A : Action φ q.stream q.t (P.map (φ.comp C)).ρ)
include h A
variable (l : Oblique.Leading (P.map (φ.comp C)) q (φ (C w)) a (φ (C e)) n g y b)
    (c : w∈ι.range)
include l c


theorem clean (hg : g∈φ.range) (hy : y∈φ.range) (ng : g≠0)
    (m : Divisor.Coefficient P ι.range e) (i : Fin 3) :
    part A.σ i (remainder q (φ (C w)) g y)=0 := by
  have v : q.stream (q.pd g)=0 := by
    change q.stream (q.p 1 g)=0
    norm_num [q.transport l.fixed]
  have z : fixed A.σ (-(2*φ (C w)*q.t)) := by
    intro j
    rw [map_neg,map_mul,map_mul,map_ofNat,A.preserve (q.still (h.base _ c)),A.preserve A.dt]
  rw [remainder,times i _ z,Parity.minus,times i _ (show fixed A.σ g from A.preserve l.fixed),
    times i _ (show fixed A.σ (q.pd g) from A.preserve v),adjacent h A l c hg hy ng m,
    partial_adjacent h A l c hg hy ng m,mul_zero,mul_zero,sub_zero,mul_zero]

end
end Three.Transfer
