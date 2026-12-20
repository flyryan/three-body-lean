import TransferRoots

/-! The sign maps commute with partial derivatives at fixed projective coordinates. -/
namespace Three.Transfer
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity SquareClasses
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {σ : Fin 3 → K →+* K} {g y b a n u : E} {w e : K} {i j : Fin 3}
    (h : P.PlanarChart ι.range φ q) (A : Action φ q.stream q.t (P.map (φ.comp C)).ρ)
include h A


omit A [CharZero K] [CharZero E] in
lemma axes (j : Fin 5) : P.axes φ j=q.v j := by
  fin_cases j <;>
    simp [Body.axes,h.x,h.r,h.y,h.d,h.z,Coordinates.c,Coordinates.d,Coordinates.t,
      Coordinates.s,Coordinates.z]

omit h [CharZero K] [CharZero E] in
lemma base_axes (j : Fin 5) (i : Fin 3) : A.σ i (q.v j)=q.v j := by
  have t := A.dt
  have r : q.stream q.s=0 := by norm_num [Coordinates.s,q.along]
  fin_cases j
  · exact A.along (show q.stream q.c=q.t by norm_num [Coordinates.c,q.along]) t i
  · exact A.along (show q.stream q.d=q.s by norm_num [Coordinates.d,q.along]) r i
  · exact A.preserve t i
  · exact A.preserve r i
  · exact A.preserve (show q.stream q.z=0 by norm_num [Coordinates.z,q.along]) i

omit [CharZero E] in
lemma differential (j : Fin 5) (i : Fin 3) (x : E) :
    q.p j (A.σ i x)=A.σ i (q.p j x) := by
  let F := fun y => A.σ i (q.p j (A.σ i y))
  have a : Law F := by
    constructor
    · intro u v
      simp only [F,map_add,(q.deriv j).add]
    · intro u v
      simp only [F,map_mul,prodD (q.deriv j),map_add,A.twice,RingHom.id_apply]
  have t : ∀ y, F y-q.p j y=0 := by
    apply h.model.kill h.toParameter (a.minus (q.deriv j))
    · intro v m
      have b : A.σ i (φ (C v))=φ (C v) := A.preserve (q.still (h.base v m)) i
      dsimp only [F]
      rw [b,h.base v m j,map_zero,sub_zero]
    · intro l
      dsimp only [F]
      rw [axes h l,base_axes A l i,q.axis]
      split <;> simp
  have u := sub_eq_zero.mp (t (A.σ i x))
  dsimp only [F] at u
  rw [A.twice] at u
  exact u.symm

end
end Three.Transfer
