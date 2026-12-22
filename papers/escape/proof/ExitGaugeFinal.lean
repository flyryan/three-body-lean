import ExitGaugeSolo

/-! A common scaled clock for the two indistinguishable product characters. -/
namespace Three.ExitGauge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]


open ExitTwin
variable [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem Frame.both (p : Frame R i D s) (d : sep 1 b h) (w : A+B≠0)
    (z : r^2=size 1 (i b) (i h) s) (o : r≠0)
    (e : made D ((i A * part₁ (i b) (i h) (i m) (i X) (i Y) s +
      i B * part₂ (i b) (i h) (i n) (i X) (i Y) s) / r^3)) :
    X=0 ∧ Y=0 := by
  obtain ⟨j,b₀,g⟩:=p.base
  have z' : r^2=size (i 1) (i b) (i h) s := by rwa [map_one]
  apply paired b₀ p.law p.step p.fix d w (m:=m) (n:=n)
  rw [←map_one i]
  refine primitive g b₀ p.law p.step p.fix z' o ?_ e
  have t (k : K) : i k∈j.fieldRange:=⟨_,b₀.base k⟩
  apply j.fieldRange.add_mem
  · apply j.fieldRange.mul_mem (t A)
    simpa only [part₁,last,I,J,map_one,map_add,map_div₀,map_sub,map_mul,map_pow,map_neg,
      map_ofNat] using mem b₀ 1 b h (-(1+b)/2) (-h/2) m X (last b h X Y) (-2*I b h*X/b)
  apply j.fieldRange.mul_mem (t B)
  simpa only [part₂,last,I,J,map_one,map_add,map_div₀,map_sub,map_mul,map_pow,map_neg,
    map_ofNat] using mem b₀ (-1) b h (-(1-b)/2) (h/2) n (-Y) (last b h X Y) (2*J b h*Y/b)

end
end Three.ExitGauge
