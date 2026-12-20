import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.CharZero.Defs

/-!
The square-class step of the free motion argument. Work inside an arbitrary
commutative ring A that is a nontrivial algebra over a characteristic-zero
field. A is **not** assumed to be a domain. Given three elements of A
whose squares lie in a subfield, the seven nonsquare tests in that field
suffice to prove that the ring they span is a field.
-/

namespace SquareClasses
variable {A : Type*} [CommRing A]

def FieldInside (S : Subring A) : Prop :=
  ∀ a ∈ S, a ≠ 0 → ∃ b ∈ S, a*b=1

def Sq (S : Subring A) (d : A) : Prop :=
  ∃ a ∈ S, d=a*a

def root (S : Subring A) (r : A) (hr : r*r ∈ S) : Subring A where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, x = a+b*r}
  zero_mem' := ⟨0,S.zero_mem,0,S.zero_mem,by ring⟩
  one_mem' := ⟨1,S.one_mem,0,S.zero_mem,by ring⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a+c,S.add_mem ha hc,b+d,S.add_mem hb hd,?_⟩
    ring
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨-a,S.neg_mem ha,-b,S.neg_mem hb,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a*c+b*d*(r*r),S.add_mem (S.mul_mem ha hc)
      (S.mul_mem (S.mul_mem hb hd) hr), a*d+b*c,
      S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc),?_⟩
    ring

variable {S : Subring A} {r a b : A}

theorem old_mem (hr : r*r ∈ S) (ha : a ∈ S) : a ∈ root S r hr :=
  ⟨a,ha,0,S.zero_mem,by ring⟩

theorem independent (hs : FieldInside S) (ns : ¬ Sq S (r*r))
    (ha : a ∈ S) (hb : b ∈ S) (eq : a+b*r=0) : b=0 := by
  by_contra bn
  obtain ⟨t,ht,eqt⟩ := hs b hb bn
  have er : r = -(a*t) := by linear_combination t*eq-r*eqt
  exact ns ⟨-(a*t), S.neg_mem (S.mul_mem ha ht), congrArg (fun z => z*z) er⟩

theorem root_field (hs : FieldInside S) (hr : r*r ∈ S)
    (ns : ¬ Sq S (r*r)) : FieldInside (root S r hr) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩ nz
  let N := a*a-b*b*(r*r)
  have hn : N ∈ S := S.sub_mem (S.mul_mem ha ha) (S.mul_mem (S.mul_mem hb hb) hr)
  have nn : N ≠ 0 := by
    intro h
    unfold N at h
    by_cases hb0 : b=0
    · rw [hb0,zero_mul,zero_mul,sub_zero] at h
      have na : a ≠ 0 := by intro ea; simp [ea,hb0] at nz
      obtain ⟨w,_,hw⟩ := hs a ha na
      exact na (by linear_combination w*h-a*hw)
    · obtain ⟨w,hw,ew⟩ := hs b hb hb0
      apply ns
      refine ⟨a*w,S.mul_mem ha hw,?_⟩
      linear_combination -w^2*h-(r*r)*(b*w+1)*ew
  obtain ⟨z,hz,ez⟩ := hs N hn nn
  refine ⟨a*z+(-(b*z))*r,⟨a*z,S.mul_mem ha hz,-(b*z),S.neg_mem (S.mul_mem hb hz),rfl⟩,?_⟩
  unfold N at ez
  linear_combination ez

theorem nonzero_product (hs : FieldInside S) (ha : a ∈ S)
    (na : a ≠ 0) (nb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  obtain ⟨t,_,et⟩ := hs a ha na
  exact nb (by linear_combination t*h-b*et)

theorem square_descent [CharZero A] (hs : FieldInside S)
    (hr : r*r ∈ S) (ns : ¬ Sq S (r*r)) {q : A} (hq : q ∈ S)
    (sq : Sq (root S r hr) q) : Sq S q ∨ Sq S (q*(r*r)) := by
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,eq⟩ := sq
  have h2 : (2:A) ∈ S := by simp
  have xx : (a*a+b*b*(r*r)-q)+(2*a*b)*r=0 := by linear_combination -eq
  have xy := independent hs ns
    (S.sub_mem (S.add_mem (S.mul_mem ha ha) (S.mul_mem (S.mul_mem hb hb) hr)) hq)
    (S.mul_mem (S.mul_mem h2 ha) hb) xx
  by_cases hb0 : b = 0
  · exact Or.inl ⟨a,ha,by simpa [hb0] using eq⟩
  · have ha0 : a = 0 := by
      by_contra na
      exact nonzero_product hs (S.mul_mem h2 ha)
        (nonzero_product hs h2 (by norm_num) na) hb0 xy
    refine Or.inr ⟨b*(r*r),S.mul_mem hb hr,?_⟩
    rw [eq, ha0]
    ring

/-- No zero divisors occur in the three-root algebra, given *only* the
seven nonsquare tests in the base and the specified spanning condition.
No domain assumption on A is used. -/
theorem three_roots [CharZero A] {x y z : A}
    (hs : FieldInside S)
    (hx : x*x ∈ S) (hy : y*y ∈ S) (hz : z*z ∈ S)
    (nx : ¬Sq S (x*x)) (ny : ¬Sq S (y*y)) (nz : ¬Sq S (z*z))
    (nyx : ¬ Sq S (y*y*(x*x)))
    (nzx : ¬ Sq S (z*z*(x*x)))
    (nzy : ¬ Sq S (z*z*(y*y)))
    (nzyx : ¬ Sq S (z*z*(y*y)*(x*x)))
    (span : ∀ t : A, t ∈ root (root (root S x hx) y (old_mem hx hy))
        z (old_mem (old_mem hx hy) (old_mem hx hz))) :
    ∀ a b : A, a*b=0 → a=0 ∨ b=0 := by
  have fy : ¬Sq (root S x hx) (y*y) := by
    intro sq
    exact (square_descent hs hx nx hy sq).elim ny nyx
  have fz : ¬Sq (root S x hx) (z*z) := by
    intro sq
    exact (square_descent hs hx nx hz sq).elim nz nzx
  have fzy : ¬Sq (root S x hx) (z*z*(y*y)) := by
    intro sq
    exact (square_descent hs hx nx (S.mul_mem hz hy) sq).elim nzy nzyx
  have step1 := root_field hs hx nx
  have gg : ¬Sq (root (root S x hx) y (old_mem hx hy)) (z*z) := by
    intro sq
    exact (square_descent step1 (old_mem hx hy) fy (old_mem hx hz) sq).elim fz fzy
  have step2 := root_field step1 (old_mem hx hy) fy
  have step3 := root_field step2 (old_mem (old_mem hx hy) (old_mem hx hz)) gg
  intro a b eq
  by_cases ha : a=0
  · exact Or.inl ha
  · exact Or.inr (Classical.byContradiction fun hb =>
        nonzero_product step3 (span a) ha hb eq)

#print axioms independent
#print axioms root_field
#print axioms square_descent
#print axioms three_roots
end SquareClasses
