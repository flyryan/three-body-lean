import ExitHermiteExact

/-! Recording a quadratic remainder, including sums whose signs coincide. -/
namespace Three.ExitHermite
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}


abbrev Row (K : Type) := Fin 3 → K

def value (i : K →+* E) (s : E) (r : Row K) := i (r 0)+i (r 1)*s+i (r 2)*s^2

def reduce (i : K →+* E) (j : FieldOf K →+* E) (D : E → E) (s : E)
    (a b h : K) (P : E) (r : Row K) :=
  integrates j D s (i a) (i b) (i h) (P-radius (i a) s*value i s r)

variable {r t : Row K}

omit [CharZero K] in
lemma reduce.negate (p : reduce i j D s (-a) b h X r) : reduce i j D s a b h X r := by
  simpa only [reduce,integrates,size,drift,radius,map_neg,neg_sq] using p

omit [CharZero K] in
lemma reduce.combine (g : Param i s j) (l : Law D) (f : ∀ a,D (i a)=0)
    (p : reduce i j D s a b h X r) (q : reduce i j D s a b h Y t) (u v : K) :
    reduce i j D s a b h (i u*X+i v*Y) (u • r+v • t) := by
  unfold reduce at *
  rw [show i u*X+i v*Y-radius (i a) s*value i s (u • r+v • t)=
    i u*(X-radius (i a) s*value i s r)+i v*(Y-radius (i a) s*value i s t) by
      simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul];ring]
  exact (p.scale l (f u) ⟨_,g.base u⟩).add l (q.scale l (f v) ⟨_,g.base v⟩)

theorem reduce.needed [IsAlgClosed K] (g : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (n : sep a b h) (p : reduce i j D s a b h X r)
    (k : integrates j D s (i a) (i b) (i h) X) : allowed a b h (r 0) (r 1) (r 2) := by
  unfold reduce at p
  obtain ⟨z,w,y⟩ := k.sub l p
  rw [sub_sub_cancel] at y
  exact ExitQuartic.mixed g l d f w n y

end
end Three.ExitHermite
