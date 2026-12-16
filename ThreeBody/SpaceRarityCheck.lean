module

public import ThreeBody.SpaceRarityCurves
public import ThreeBody.SpaceRarityForces

/-! # Tests on the derivative and second derivative -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

def inspect (a n r t d : Hull) (e : Arc.Expr) : Row Hull :=
  let x := rate a n r t d
  let y := bend a n r t d
  Arc.Expr.run point ⟨a,x.u,y.u⟩ ⟨n,x.v,y.v⟩ ⟨t,t,t⟩ ⟨d,d,d⟩ e

def low (x : Row Hull) := x.val.misses || x.speed.below
def high (x : Row Hull) := x.speed.misses || x.change.above

def clear (e : Arc.Expr) (test : Row Hull → Bool) (a t d : Hull) :=
  let n := bshare a t d
  let r := bpress a n t
  (t-d).above || ((bden t d).above && (r.below || (bscale a n t d).misses ||
    ((pivot a n r t d).above && test (inspect a n r t d e))))

variable {A N R T D : Hull} {k t : ℝ}

lemma inspect_ok (ha : A.holds (axis k t)) (hn : N.holds (mate k t))
    (hr : R.holds (location k t)) (ht : T.holds t) (hd : D.holds (k*t))
    (he : (bden T D).above=true) (hp : (pivot A N R T D).above=true) (e : Arc.Expr) :
    Covers (inspect A N R T D e) (Arc.moving k t e) := by
  have hx := rate_ok ha hn hr ht hd he hp
  have hy := bend_ok ha hn hr ht hd he hp
  unfold inspect Arc.moving
  apply Covers.run
  · exact ⟨ha,hx.u,hy.u⟩
  · exact ⟨hn,hx.v,hy.v⟩
  · exact ⟨ht,ht,ht⟩
  exact ⟨hd,hd,hd⟩

lemma scale_ok {a n d : ℝ} (ha : A.holds a) (hn : N.holds n)
    (ht : T.holds t) (hd : D.holds d) :
    (bscale A N T D).holds (Arc.scale a n t d) := by
  rw [holds,band_scale]
  exact Arc.scale_ok ha hn ht hd

lemma fails (h : Zone k t) (e : Arc.Expr) (test : Row Hull → Bool)
    (hy : ∀ X, Covers X (Arc.moving k t e) → test X=false)
    (ha : A.holds (axis k t)) (ht : T.holds t) (hd : D.holds (k*t)) :
    clear e test A T D=false := by
  have hg := (sub_ok ht hd).not_above (sub_nonpos.mpr h.ahead)
  simp only [clear,hg,Bool.false_or]
  apply Band.not_both
  intro he
  have hn : (bshare A T D).holds (mate k t) := share_ok ha ht hd he
  have hr := press_ok ha hn ht
  have h₀ := hr.not_below h.admissible.offset.le
  have h₁ := (scale_ok ha hn ht hd).not_miss h.admissible.mass
  simp only [h₀,h₁,Bool.false_or]
  apply Band.not_both
  intro hp
  exact hy _ (inspect_ok ha hn hr ht hd he hp e)

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
