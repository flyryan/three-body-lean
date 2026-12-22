import TransferMiddle

/-! The slope coefficient, the adjacent velocity coefficient and its d derivative pass the sign test. -/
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


variable (hg : g∈φ.range) (hy : y∈φ.range) (ng : g≠0) (m : Divisor.Coefficient P ι.range e)
include hg hy ng m

omit [CharZero E] in
lemma remove (i : Fin 3) : part A.σ i (φ (C e))=0 := by
  obtain ⟨σ,s⟩ := Divisor.signs h.model
  have v := integrate h A l c s hg hy ng i
  have u := Primitive.vanish h.model s m v
  have p := transport (agrees h A s) i e
  rw [u,map_zero] at p
  exact p.symm

lemma adjacent (i : Fin 3) : part A.σ i y=0 := by
  have z := project h A l c i
  rw [remove h A l c hg hy ng m,zero_mul] at z
  have b := character (symmetry h A) i y i
  rw [A.preserve z,ite_eq_left rfl] at b
  apply mul_left_cancel₀ (show (2:E)≠0 by norm_num)
  linear_combination b

lemma partial_adjacent (i : Fin 3) : part A.σ i (q.pd y)=0 := by
  change part A.σ i (q.p 1 y)=0
  rw [←diff (q.deriv 1) (differential h A 1),adjacent h A l c hg hy ng m,
    (q.deriv 1).zero]

end
end Three.Transfer
