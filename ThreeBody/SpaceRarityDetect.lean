module

public import ThreeBody.SpaceRarityWhich

/-! # Rational brackets for the two changes of count -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice

/-- The observation to set to zero. The first test looks for the moving
root, while the second uses the derivative at a minimum. -/
noncomputable def target (second : Bool) (k t : ℝ) : ℝ :=
  if second then (moving k t rock).speed else V k t

def guarded (A T D : Band) :=
  let a := Hull.get A
  let t := Hull.get T
  let d := Hull.get D
  let n := Hull.bshare a t d
  (Hull.bden t d).above && (Hull.pivot a n (Hull.locationBox a t d) t d).above

def observe (second : Bool) (A T D : Band) :=
  let a := Hull.get A
  let t := Hull.get T
  let d := Hull.get D
  let n := Hull.bshare a t d
  if second then (Hull.inspect a n (Hull.locationBox a t d) t d rock).speed.band
  else (Hull.bswing a n t d).band

def central (T : Band) :=
  decide (7*Band.unit≤1024*T.lo ∧ 2048*T.hi≤21*Band.unit)

variable {A K T D : Band} {k t : ℝ}

lemma central_ok (ht : T.contains t) (hc : central T=true) : t∈core := by
  obtain ⟨hl,hh⟩ := of_decide_eq_true hc
  have hl' : (7:ℝ)*Band.unit≤1024*T.lo := by exact_mod_cast hl
  have hh' : (2048:ℝ)*T.hi≤21*Band.unit := by exact_mod_cast hh
  constructor
  · apply le_of_mul_le_mul_right _ Band.unit_pos
    linarith only [hl',ht.1]
  apply le_of_mul_le_mul_right _ Band.unit_pos
  linarith only [hh',ht.2]

lemma observe_ok (s : Bool) (hz : Zone k t)
    (ha : straddle A T D=true) (hg : guarded A T D=true)
    (ht : T.contains t) (hd : D.contains (k*t)) :
    (observe s A T D).contains (target s k t) := by
  obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp hg
  have i : Hull.Inputs k t (Hull.get A) (Hull.get T) (Hull.get D) :=
    ⟨Hull.of_get (faces ha hz ht hd).1,Hull.of_get ht,Hull.of_get hd,he⟩
  cases s
  · exact i.slide
  exact (Hull.inspect_ok i.mean i.mate i.press i.time i.angle i.denom hp rock).speed

lemma target_cont (s : Bool) (hk : k∈window) : ContinuousOn (target s k) core := by
  intro x hx
  cases s
  · exact ((in_core hk hx).continuous_val slide).continuousWithinAt
  exact ((in_core hk hx).continuous_speed rock).continuousWithinAt

namespace Patch

def detects (p : Patch) (K : Band) (s : Bool) :=
  let T := p.time
  let L := pinned T.lo
  let R := pinned T.hi
  decide (T.lo≤T.hi) && central T && straddle p.whole T (K*T) &&
    straddle p.left L (K*L) && guarded p.left L (K*L) &&
    straddle p.right R (K*R) && guarded p.right R (K*R) &&
    opposite (observe s p.left L (K*L)) (observe s p.right R (K*R))

def residual (p : Patch) (K : Band) :=
  rockBox p.whole p.time (K*p.time)

end Patch
end Arc.Slice

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
