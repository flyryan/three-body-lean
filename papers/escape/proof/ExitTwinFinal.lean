import ExitTwinDeterminant

/-! A primitive of the combined character forces both remaining diagonal products to vanish. -/
namespace Three.ExitTwin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite ExitPair
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}
  {A B n : K}


def part₁ (b h m x y s : K) :=
  numerator 1 b h (-(1+b)/2) (-h/2) m x (last b h x y) (-2*I b h*x/b) s

def part₂ (b h n x y s : K) :=
  numerator (-1) b h (-(1-b)/2) (h/2) n (-y) (last b h x y) (2*J b h*y/b) s

omit [CharZero K] in
lemma first_row (p : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ a,D (i a)=0) (b h m x y : K) :
    reduce i j D s 1 b h (part₁ (i b) (i h) (i m) (i x) (i y) s) (first b h m x y) := by
  have t:=reduction p l d f 1 b h (-(1+b)/2) (-h/2) m x (last b h x y) (-2*I b h*x/b)
  simpa only [part₁,first,last,I,J,map_one,map_add,map_div₀,map_sub,map_mul,map_pow,map_neg,
    map_ofNat] using t

omit [CharZero K] in
lemma second_row (p : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ a,D (i a)=0) (b h n x y : K) :
    reduce i j D s 1 b h (part₂ (i b) (i h) (i n) (i x) (i y) s) (second b h n x y) := by
  have t:=(reduction p l d f (-1) b h (-(1-b)/2) (h/2) n (-y) (last b h x y) (2*J b h*y/b)).negate
  simpa only [part₂,second,last,I,J,map_one,map_add,map_div₀,map_sub,map_mul,map_pow,map_neg,
    map_ofNat] using t

theorem paired [IsAlgClosed K] (p : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (n₀ : sep 1 b h) (e : A+B ≠ 0)
    (g : integrates j D s 1 (i b) (i h)
      (i A*part₁ (i b) (i h) (i m) (i x) (i y) s +
        i B*part₂ (i b) (i h) (i n) (i x) (i y) s)) :
    x=0 ∧ y=0 := by
  have t:=(first_row p l d f b h m x y).combine p l f (second_row p l d f b h n x y) A B
  exact cancel n₀ e m n x y _ rfl (t.needed p l d f n₀ (by simpa only [map_one] using g))

end
end Three.ExitTwin
