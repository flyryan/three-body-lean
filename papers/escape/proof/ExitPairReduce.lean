import ExitPairDivide

/-! Differentiating the removed primitive inside the rational clock field. -/
namespace Three.ExitPair
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


variable (p : Param i s j)

omit [CharZero K] in
lemma closed (p : Param i s j) (a b h c q x w : K) :
    part (i a) (i b) (i h) (i c) (i q) (i x) (i w) s∈j.fieldRange := by
  have u (a : K) : i a ∈ j.fieldRange := ⟨_,p.base a⟩
  have t : s∈j.fieldRange:=⟨_,p.var⟩
  unfold part radius
  repeat' first | apply j.fieldRange.sub_mem | apply j.fieldRange.mul_mem |
    apply j.fieldRange.add_mem | apply j.fieldRange.pow_mem | exact t | apply u

omit [CharZero K] in
lemma diff (i : K →+* E) (a b h c q x w : K)
    (l : Law D) (d : D s=1) (f : ∀ r,D (i r)=0) :
    D (part (i a) (i b) (i h) (i c) (i q) (i x) (i w) s)=
      change (i a) (i b) (i h) (i c) (i q) (i x) (i w) s := by
  simp only [part,change,radius,sq,l.add,l.sub,prodD l,d,f]
  ring

omit [CharZero K] in
include p in
theorem reduction (l : Law D) (d : D s=1) (f : ∀ r,D (i r)=0) (a b h c q m x y w : K) :
    reduce i j D s a b h (numerator (i a) (i b) (i h) (i c) (i q) (i m) (i x) (i y) (i w) s)
      (row a b h c q m x y w) := by
  exact ⟨_,closed p a b h c q x w,by rw [diff _ _ _ _ _ _ _ _ l d f];exact divide _ _ _ _ _ _ _ _ _ _ _⟩

end
end Three.ExitPair
