module

public import ThreeBody.SpaceRarityOptLinear

/-! # Products and correctness of the interval evaluation -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Rarity.Hull
variable {A B : Jet Hull} {f j : Jet ℝ} {g h m n r x y : ℝ}

lemma Controls.times (a : Controls A f g h r x y) (b : Controls B j m n r x y) :
    Controls (A.times B) (f.times j) (g*m) (h*n) r x y := by
  refine ⟨times_ok a.base b.base,times_ok a.far b.far,times_ok a.shift b.shift,
    plus_ok (times_ok a.dx b.base) (times_ok a.base b.dx),
    plus_ok (times_ok a.dy b.base) (times_ok a.base b.dy),?_,?_,?_⟩
  · obtain ⟨p,hp,ha⟩ := a.vertical
    obtain ⟨q,hq,hb⟩ := b.vertical
    refine ⟨p*n+f.val*q,plus_ok (times_ok hp b.shift) (times_ok a.base hq),?_⟩
    simp only [Jet.times]
    linear_combination n*ha + f.val*hb
  · obtain ⟨p,q,hp,hq,ha⟩ := a.first
    obtain ⟨u,v,hu,hv,hb⟩ := b.first
    refine ⟨p*m+f.val*u,q*m+f.val*v,
      plus_ok (times_ok hp b.far) (times_ok a.base hu),
      plus_ok (times_ok hq b.far) (times_ok a.base hv),?_⟩
    simp only [Jet.times]
    linear_combination m*ha + f.val*hb
  obtain ⟨p,q,hp,hq,hs⟩ := b.first
  obtain ⟨u,v,w,hu,hv,hw,ha⟩ := a.second
  obtain ⟨i,l,o,hi,hl,ho,hb⟩ := b.second
  refine ⟨u*m+f.val*i+f.dx*p,v*m+f.val*l+f.dx*q+f.dy*p,w*m+f.val*o+f.dy*q,
    plus_ok (plus_ok (times_ok hu b.far) (times_ok a.base hi)) (times_ok a.dx hp),
    plus_ok (plus_ok (plus_ok (times_ok hv b.far) (times_ok a.base hl))
      (times_ok a.dx hq)) (times_ok a.dy hp),
    plus_ok (plus_ok (times_ok hw b.far) (times_ok a.base ho)) (times_ok a.dy hq),?_⟩
  simp only [Jet.times]
  linear_combination m*ha + f.val*hb + (f.dx*x+f.dy*y)*hs

/-- All seven enclosures are obtained from one expression. -/
lemma controls {R W T D : Hull} {s w t d u v : ℝ}
    (hr : R.holds r) (hs : R.holds s) (hw : W.holds w)
    (ht : T.holds t) (hd : D.holds d) (hu : T.holds u) (hv : D.holds v) (e : Expr) :
    Controls (Jet.ball R W T D e) (Jet.real r w t d e)
      (e.scalar r w u v) (e.scalar s w t d) (s-r) (u-t) (v-d) := by
  unfold Jet.ball Jet.real
  induction e with
  | mean =>
    simp only [Jet.eval,Expr.scalar,Nat.cast_zero,Nat.cast_one]
    exact Controls.affine hr hr hs first nil nil (by ring) (by ring)
  | share =>
    simp only [Jet.eval,Expr.scalar,Nat.cast_zero]
    exact Controls.affine hw hw hw nil nil nil (by ring) (by ring)
  | time =>
    simp only [Jet.eval,Expr.scalar,Nat.cast_zero,Nat.cast_one]
    exact Controls.affine ht hu ht nil first nil (by ring) (by ring)
  | angle =>
    simp only [Jet.eval,Expr.scalar,Nat.cast_zero,Nat.cast_one]
    exact Controls.affine hd hv hd nil nil first (by ring) (by ring)
  | num i =>
    simp only [Jet.eval,Expr.scalar,Nat.cast_zero]
    exact Controls.affine (nat i) (nat i) (nat i) nil nil nil (by ring) (by ring)
  | neg _ i => exact i.neg
  | add _ _ i k => exact i.plus k
  | sub _ _ i k => exact i.minus k
  | mul _ _ i k => exact i.times k

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
