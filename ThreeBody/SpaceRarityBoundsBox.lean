module

public import ThreeBody.SpaceRaritySpecials
public import ThreeBody.SpaceRarityTrack

/-! # Outward enclosures for the location tests -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Narrow

def bden (t d : Band) := 63+(375-525*d)*t

def bshare (a t d : Band) := ((525*d-125)*a-225*d+75)/bden t d

def bpress (a n t : Band) := 1-36*(a+t*n)+10*t*(15*a+5*(t*n)-3)

def bscale (a n t d : Band) := 278784*a*t*(4*d-3*t)^3-25*(n*bpress a n t)^2

def bswing (a n t d : Band) := bP4 a n t*bP7 a n t d-bP5 a n t*bP6 a n t d

def bcost (a n t d : Band) :=
  let l := bP6 a n t d
  let h := bP7 a n t d
  bP9 a n t*h*h-bP10 a n t*h*l+bP11 a n t*l*l

variable {A N T D : Band} {a n t d : ℝ}

lemma den_ok (ht : T.contains t) (hd : D.contains d) : (bden T D).contains (den t d) :=
  Band.add (Band.num 63) (Band.mul
    (Band.sub (Band.num 375) (Band.mul (Band.num 525) hd)) ht)

lemma share_ok (ha : A.contains a) (ht : T.contains t) (hd : D.contains d)
    (he : 0<(bden T D).lo) : (bshare A T D).contains (share a t d) := by
  unfold share bshare
  exact Band.div (Band.add (Band.sub (Band.mul (Band.sub (Band.mul (Band.num 525) hd)
    (Band.num 125)) ha) (Band.mul (Band.num 225) hd)) (Band.num 75)) (den_ok ht hd) he

lemma press_ok (ha : A.contains a) (hn : N.contains n) (ht : T.contains t) :
    (bpress A N T).contains (press a n t) := by
  unfold bpress press
  exact Band.add (Band.sub Band.one (Band.mul (Band.num 36) (Band.add ha (Band.mul ht hn))))
    (Band.mul (Band.mul (Band.num 10) ht) (Band.sub (Band.add (Band.mul (Band.num 15) ha)
      (Band.mul (Band.num 5) (Band.mul ht hn))) (Band.num 3)))

lemma scale_ok (ha : A.contains a) (hn : N.contains n) (ht : T.contains t) (hd : D.contains d) :
    (bscale A N T D).contains (scale a n t d) := by
  unfold bscale scale
  exact Band.sub (Band.mul (Band.mul (Band.mul (Band.num 278784) ha) ht)
    (Band.pow (Band.sub (Band.mul (Band.num 4) hd) (Band.mul (Band.num 3) ht)) 3))
    (Band.mul (Band.num 25) (Band.pow (Band.mul hn (press_ok ha hn ht)) 2))

lemma swing_ok (ha : A.contains a) (hn : N.contains n) (ht : T.contains t)
    (hd : D.contains d) : (bswing A N T D).contains (swing a n t d) :=
  Band.sub (Band.mul (nearP4 ha hn ht) (nearP7 ha hn ht hd))
    (Band.mul (nearP5 ha hn ht) (nearP6 ha hn ht hd))

lemma cost_ok (ha : A.contains a) (hn : N.contains n) (ht : T.contains t)
    (hd : D.contains d) : (bcost A N T D).contains (cost a n t d) := by
  have hl := nearP6 ha hn ht hd
  have hh := nearP7 ha hn ht hd
  exact Band.add (Band.sub (Band.mul (Band.mul (nearP9 ha hn ht) hh) hh)
    (Band.mul (Band.mul (nearP10 ha hn ht) hh) hl))
    (Band.mul (Band.mul (nearP11 ha hn ht) hl) hl)

variable {k : ℝ}

open Set Filter
open scoped Topology

/-- The entire box is already in the smaller region. -/
def inside (T D : Band) : Bool :=
  decide (Band.unit<256*T.lo ∧ 2048*T.hi<29*Band.unit ∧ 64*D.hi<7*Band.unit)

lemma inside_ok (ht : T.contains t) (hd : D.contains (k*t)) (hk : 1<k)
    (h : inside T D=true) : Interior k t := by
  unfold inside at h
  obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true h
  have h₀' : (Band.unit:ℝ)<256*T.lo := by exact_mod_cast h₀
  have h₁' : 2048*(T.hi:ℝ)<29*Band.unit := by exact_mod_cast h₁
  have h₂' : 64*(D.hi:ℝ)<7*Band.unit := by exact_mod_cast h₂
  have hl : 1/256<t := by
    apply lt_of_mul_lt_mul_right _ Band.unit_pos.le
    linarith only [h₀',ht.1]
  have hu : t<29/2048 := by
    apply lt_of_mul_lt_mul_right _ Band.unit_pos.le
    linarith only [h₁',ht.2]
  have hm : k*t<7/64 := by
    apply lt_of_mul_lt_mul_right _ Band.unit_pos.le
    linarith only [h₂',hd.2]
  refine ⟨⟨hk,hl.le,hu.le,hm.le⟩,?_⟩
  filter_upwards [Ioo_mem_nhds hl hu,
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const hm]
    with s hs he
  exact ⟨hk,hs.1.le,hs.2.le,he.le⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
