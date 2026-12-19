import NullLine
import Fixed

/-! A simple zero and a complementary open condition on a free line. -/
namespace Three.ZPlane
noncomputable section
open Polynomial SquareClasses
variable {E : Type*} [Field E] {D : E → E} {d : Law D}
  {t u v x y q : E}

/-- A polynomial in the running parameter with the indicated initial
value, nonzero at the marked point. -/
def Away {D : E → E} (d : Law D) (t x : E) :=
  ∃ p∈(track d).lines, p.eval 0=x ∧ p.eval t≠0

def Simple {D : E → E} (d : Law D) (t x : E) :=
  ∃ p∈(track d).lines, p.eval 0=x ∧ p.eval t=0 ∧ (derivative p).eval t≠0

lemma Away.fixed (d : Law D) (t : E) (h : D x=0) (nx : x≠0) : Away d t x :=
  ⟨_,(track d).c_mem (x:=x) h,eval_C,by rwa [eval_C]⟩
lemma Away.mul (a : Away d t x) (b : Away d t y) : Away d t (x*y) := by
  obtain ⟨p,hp,rfl,n⟩ := a
  obtain ⟨r,hr,rfl,m⟩ := b
  exact ⟨_,(track d).lines.mul_mem hp hr,eval_mul,by rw [eval_mul];exact mul_ne_zero n m⟩
lemma Away.shift (d : Law D) (h : D x=u) (k : D u=0) (n : x+u*t≠0) : Away d t x :=
  ⟨_,(track d).shift_mem (x:=x) (u:=u) h k,by simp,by simpa using n⟩
lemma Away.ratio (a : Away d t x) : x∈(track d).ratios := by
  obtain ⟨p,hp,rfl,-⟩ := a
  exact (track d).line_ratio hp

lemma Simple.shift (d : Law D) (h : D x=u) (k : D u=0) (e : x+u*t=0)
    (n : u≠0) : Simple d t x := by
  refine ⟨_,(track d).shift_mem (x:=x) (u:=u) h k,by simp,by simpa using e,?_⟩
  simpa using n
lemma Simple.mul (a : Simple d t x) (b : Away d t y) : Simple d t (x*y) := by
  obtain ⟨p,hp,rfl,ex,ep⟩ := a
  obtain ⟨r,hr,rfl,er⟩ := b
  refine ⟨_,(track d).lines.mul_mem hp hr,eval_mul,by simp [ex],?_⟩
  simpa [derivative_mul,ex] using mul_ne_zero ep er
lemma Simple.ratio (a : Simple d t x) : x∈(track d).ratios := by
  obtain ⟨p,hp,rfl,-,-⟩ := a
  exact (track d).line_ratio hp

variable [CharZero E]

lemma Simple.odd (a : Simple d t x) : ¬ Sq (track d).ratios x := by
  rintro ⟨z,hz,ez⟩
  obtain ⟨p,hp,ep,r,n⟩ := a
  obtain ⟨m,b,hb,ee⟩ := (track d).square_on_line hp hz (ep.trans ez)
  have e := root_odd (r:=1) r n hb (by simpa using ee : m*m=p*1*(b*b))
  simp at e

/-- A single independent square class remains after including
three other classes that are units at its marked zero. -/
lemma disjoint {x y z : E} {B : Subring E}
    (a : Simple d t q) (b : Away d t (x*x)) (c : Away d t (y*y))
    (e : Away d t (z*z)) (f : FieldInside B)
    (s : Seven B (x*x) (y*y) (z*z)) (inc : B ≤ (track d).ratios)
    (mq : q∈B) : ¬Sq (tower s) q := by
  have fy : ¬Sq (root B x s.ma) (y*y) := fun u =>
    (square_descent f s.ma s.na s.mb u).elim s.nb s.ba
  have fz : ¬Sq (root B x s.ma) (z*z) := fun u =>
    (square_descent f s.ma s.na s.mc u).elim s.nc s.ca
  have fzy : ¬Sq (root B x s.ma) (z*z*(y*y)) := fun u =>
    (square_descent f s.ma s.na (B.mul_mem s.mc s.mb) u).elim s.cb s.cba
  have fx := root_field f s.ma s.na
  have fxy := root_field fx (old_mem s.ma s.mb) fy
  have uz : ¬Sq (root (root B x s.ma) y (old_mem s.ma s.mb)) (z*z) :=
    fun u => (square_descent fx _ fy (old_mem s.ma s.mc) u).elim fz fzy
  have out (r : E) (sr : Simple d t r) : ¬Sq B r := by
    rintro ⟨w,hw,v⟩
    exact sr.odd ⟨w,inc hw,v⟩
  have splitX (r : E) (mr : r∈B) (sr : Simple d t r) :
      ¬Sq (root B x s.ma) r :=
    fun u => (square_descent f _ s.na mr u).elim (out _ sr) (out _ (sr.mul b))
  have splitY (r : E) (mr : r∈B) (sr : Simple d t r) :
      ¬Sq (root (root B x s.ma) y (old_mem s.ma s.mb)) r :=
    fun u => (square_descent fx _ fy (old_mem _ mr) u).elim (splitX _ mr sr)
      (splitX _ (B.mul_mem mr s.mb) (sr.mul c))
  exact fun u => (square_descent fxy _ uz (old_mem _ (old_mem _ mq)) u).elim
    (splitY _ mq a) (splitY _ (B.mul_mem mq s.mc) (a.mul e))

end
end Three.ZPlane
