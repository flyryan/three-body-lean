module

public import Tack.Level
public import Tack.Pair
public import Tack.Three

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

/-- Four labels.  Each absolute slope carries the height eigenvector.  If
the mixed first variation vanishes on its full orthogonal complement, the
configuration admits one of the two rigid label actions. -/
theorem Diagram.frame (D : Diagram m X Y) : Frame m Y := by
  by_cases v : ∃ i,Y i=0
  · exact D.at_zero v
  push Not at v
  obtain ⟨a,b,c,d,l,u,w,y,h⟩ := rearrange Y D.varied
  obtain ⟨g,p⟩ := D.maximal
  rcases u.eq_or_lt with r|r
  · rcases y.eq_or_lt with s|s
    · exact two D p v l r s
    rcases w.eq_or_lt with t|t
    · exact (singleton D p v l r t).elim
    have f := u.trans_lt t
    have H := build_fence D v p f.ne h.ne s.ne
    exact (H.ends l r (H.skip f s) (H.skip t s)).elim
  rcases y.eq_or_lt with s|s
  · rcases w.eq_or_lt with t|t
    · exact (singleton D p v l.roll t s).elim
    have H := build_fence D v p r.ne (r.trans t).ne t.ne
    exact (H.ends l.roll.roll.last s (fun e=>H.skip r t e.rev)
      (fun e=>H.skip r (t.trans_le y) e.rev)).elim
  have H := build_fence D v p r.ne h.ne (w.trans_lt s).ne
  rcases w.eq_or_lt with t|t
  · exact (H.middle l r t s).elim
  exact (H.chain l r t s).elim

end Tack
