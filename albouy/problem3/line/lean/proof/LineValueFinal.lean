import LineValueApproach

/-! A positive Euler direction admits no branch of normalized order at least one. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {E : Type*} [Field E] {P : Point ℝ E} {s x A B : E} {D : E → E}
  {a b c t q : ℝ}


def Along (P : Point ℝ E) (D : E → E) (s x A B : E) (a b c t : ℝ) : Prop :=
  Law D ∧ D (s-P.i t)=1 ∧ s-P.i t≠0 ∧ Value P s t ∧ Quiet P (logD D (s-P.i t)) ∧
    System D x A B (LineBalance.first (P.i a) (P.i b) (P.i c) s)
      (turn (P.i a) (P.i b) (P.i c) s)

theorem Along.equation (l : Along P D s x A B a b c t) (r : Root a b c t)
    (g : Value P ((s-P.i t)*ratio D x) q) (n : q*(q+1)≠0) :
    LineBalance.slope a b c t*q^2 + (2+q)*LineBalance.first a b c t = 0 := by
  obtain ⟨d,e,u,v,h,k⟩ := l
  have m := r.ratio.ne'
  have i := (add_pos zero_lt_one r.ratio).ne'
  have two : Value P (2:E) 2 := by simpa only [one_add_one_eq_two] using P.one.add P.one
  have w := (k.central d e u).order h g n (v.direction m i u r.central) (v.force m i a b c) two
  linear_combination -w

theorem Along.low (l : Along P D s x A B a b c t) (r : Root a b c t)
    (g : Value P ((s-P.i t)*ratio D x) q) : q<1 := by
  by_contra! h
  exact (r.no_high h).ne' (l.equation r g (by
    have : 0 < q := by linarith
    positivity))

end
end Three.LineValue
