module

public import ThreeBody.SpaceRarityFaces

/-! # Certified existence across an interval of light-pair splits -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice
open Set

variable {A K T : Band} {k t : ℝ}

/-- Use the same box test for either equation. -/
def eqn : Bool → Arc.Expr
  | true => slide
  | false => rock

def test (s : Bool) (A T D : Band) : Band :=
  if s then bswing A (bshare A T D) T D else rockBox A T D

lemma test_ok {s : Bool} {D : Band} (h : straddle A T D=true) (hz : Zone k t)
    (ht : T.contains t) (hd : D.contains (k*t)) :
    (test s A T D).contains (moving k t (eqn s)).val := by
  cases s
  · exact rock_ok h hz ht hd
  obtain ⟨ha,he⟩ := faces h hz ht hd
  rw [eqn,slide_eq]
  exact swing_ok ha (share_ok ha ht hd he) ht hd

/-- A parameter interval, an enclosure of all its implicit means and
two tighter enclosures at the ends. -/
structure Patch where
  time : Band
  whole : Band
  left : Band
  right : Band

def opposite (A B : Band) := (A.above && B.below) || (A.below && B.above)

lemma crossing {A B : Band} {a b : ℝ} (ha : A.contains a) (hb : B.contains b)
    (he : opposite A B=true) : (0<a ∧ b<0) ∨ (a<0 ∧ 0<b) := by
  simp only [opposite,Bool.or_eq_true,Bool.and_eq_true] at he
  exact he.imp (fun h => ⟨lower ha h.1,upper hb h.2⟩) (fun h => ⟨upper ha h.1,lower hb h.2⟩)

namespace Patch

def crosses (p : Patch) (K : Band) (s : Bool) :=
  let T := p.time
  let L := pinned T.lo
  let R := pinned T.hi
  decide (T.lo<T.hi) && inside T (K*T) &&
    straddle p.whole T (K*T) &&
    straddle p.left L (K*L) && straddle p.right R (K*R) &&
    opposite (test s p.left L (K*L)) (test s p.right R (K*R))

def image (p : Patch) (K : Band) := offset p.whole p.time (K*p.time)

theorem hits {p : Patch} {s : Bool} (hk : 1<k) (hk' : K.contains k)
    (hp : p.crosses K s=true) :
    ∃ t, zero k (eqn s) t ∧ (p.image K).contains (location k t) := by
  simp only [crosses,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨ht,hi⟩,hw⟩,hl⟩,hr⟩,hs⟩ := hp
  let T := p.time
  let f := fun u => (moving k u (eqn s)).val
  have h₁ : ∀ u, T.contains u → Interior k u :=
    fun _ hx => inside_ok hx (Band.mul hk' hx) hk hi
  have hd : value T.lo≤value T.hi := (monotone ht).le
  have hc : ContinuousOn f (Icc (value T.lo) (value T.hi)) := by
    intro x hx
    exact ((h₁ x ((limits T _).mpr hx)).continuous_val _).continuousWithinAt
  obtain ⟨x₁,x₂⟩ := span ht.le
  have hf : (0<f (value T.lo) ∧ f (value T.hi)<0) ∨
      (f (value T.lo)<0 ∧ 0<f (value T.hi)) :=
    crossing (test_ok hl (h₁ _ x₁).toZone (pin _) (Band.mul hk' (pin _)))
      (test_ok hr (h₁ _ x₂).toZone (pin _) (Band.mul hk' (pin _))) hs
  have hm : 0 ∈ f '' Icc (value T.lo) (value T.hi) := by
    rcases hf with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc' hd hc ⟨r.le,l.le⟩
    exact intermediate_value_Icc hd hc ⟨l.le,r.le⟩
  obtain ⟨u,hu,hf⟩ := hm
  have hx := (limits T _).mpr hu
  exact ⟨u,⟨h₁ u hx,hf⟩,location_ok hw (h₁ u hx).toZone hx (Band.mul hk' hx)⟩

end Patch
end Arc.Slice

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
