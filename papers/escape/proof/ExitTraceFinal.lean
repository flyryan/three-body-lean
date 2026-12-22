import ExitTraceSquare

/-! Descent from any algebraic primitive to the rational remainder test. -/
namespace Three.ExitTrace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitHermite
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}


variable [Algebra R E] [FiniteDimensional R E] [IsGalois R E]

omit [CharZero K] in
theorem primitive (g : Base R j) (p : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ a,D (i a)=0) (q : r^2=size (i a) (i b) (i h) s) (n : r≠0)
    (u₀ : u∈j.fieldRange) (e : made D (u/r^3)) :
    integrates j D s (i a) (i b) (i h) u := by
  obtain ⟨B,w⟩:=clear l d (f a) (f b) (f h) q n e
  have z (k : K) : i k∈j.fieldRange:=⟨_,p.base k⟩
  have t : s∈j.fieldRange:=⟨_,p.var⟩
  refine descend g p l d f ?_ ?_ u₀ w
  · unfold size radius
    repeat' first | apply j.fieldRange.mul_mem | apply j.fieldRange.add_mem |
      apply j.fieldRange.pow_mem | exact t | apply z
  unfold drift radius
  repeat' first | apply j.fieldRange.mul_mem | apply j.fieldRange.add_mem |
    apply j.fieldRange.pow_mem | exact t | apply z

end
end Three.ExitTrace
