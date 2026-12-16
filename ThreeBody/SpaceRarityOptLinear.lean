module

public import ThreeBody.SpaceRarityOptJet

/-! # Exact secant and quadratic remainder identities -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Rarity.Hull

/-- Simultaneous secant enclosures for a change in r or in (t,d).
The quadratic expansion has the specified linear part at its base.
There are no omitted higher-order terms. -/
structure Controls (A : Jet Hull) (f : Jet ℝ) (g h r x y : ℝ) : Prop where
  base : A.val.holds f.val
  far : A.val.holds g
  shift : A.val.holds h
  dx : A.dx.holds f.dx
  dy : A.dy.holds f.dy
  vertical : ∃ b, A.dr.holds b ∧ h-f.val=b*r
  first : ∃ p q, A.dx.holds p ∧ A.dy.holds q ∧ g-f.val=p*x+q*y
  second : ∃ u v w, A.xx.holds u ∧ A.xy.holds v ∧ A.yy.holds w ∧
    g-f.val=f.dx*x+f.dy*y+(u*x^2+v*x*y+w*y^2)

namespace Controls
variable {A B : Jet Hull} {f j : Jet ℝ} {g h m n r x y : ℝ}

lemma affine {a c b : ℝ} {Z U V W : Hull}
    (ha : Z.holds a) (hg : Z.holds g) (hh : Z.holds h)
    (hc : U.holds c) (hb : V.holds b) {p : ℝ} (hp : W.holds p)
    (hr : h-a=c*r) (hs : g-a=b*x+p*y) :
    Controls ⟨Z,U,V,W,0,0,0⟩ ⟨a,c,b,p,0,0,0⟩ g h r x y :=
  ⟨ha,hg,hh,hb,hp,⟨c,hc,hr⟩,⟨b,p,hb,hp,hs⟩,⟨0,0,0,nil,nil,nil,by simpa using hs⟩⟩

lemma plus (a : Controls A f g h r x y) (b : Controls B j m n r x y) :
    Controls (A.plus B) (f.plus j) (g+m) (h+n) r x y := by
  refine ⟨plus_ok a.base b.base,plus_ok a.far b.far,plus_ok a.shift b.shift,
    plus_ok a.dx b.dx,plus_ok a.dy b.dy,?_,?_,?_⟩
  · obtain ⟨p,hp,ha⟩ := a.vertical
    obtain ⟨p₁,hp₁,hb⟩ := b.vertical
    refine ⟨p+p₁,plus_ok hp hp₁,?_⟩
    simp only [Jet.plus]
    linear_combination ha + hb
  · obtain ⟨p,q,hp,hq,ha⟩ := a.first
    obtain ⟨p₁,q₁,hp₁,hq₁,hb⟩ := b.first
    refine ⟨p+p₁,q+q₁,plus_ok hp hp₁,plus_ok hq hq₁,?_⟩
    simp only [Jet.plus]
    linear_combination ha + hb
  · obtain ⟨p,q,u,hp,hq,hu,ha⟩ := a.second
    obtain ⟨p₁,q₁,u₁,hp₁,hq₁,hu₁,hb⟩ := b.second
    refine ⟨p+p₁,q+q₁,u+u₁,plus_ok hp hp₁,plus_ok hq hq₁,plus_ok hu hu₁,?_⟩
    simp only [Jet.plus]
    linear_combination ha + hb

lemma minus (a : Controls A f g h r x y) (b : Controls B j m n r x y) :
    Controls (A.minus B) (f.minus j) (g-m) (h-n) r x y := by
  refine ⟨sub_ok a.base b.base,sub_ok a.far b.far,sub_ok a.shift b.shift,
    sub_ok a.dx b.dx,sub_ok a.dy b.dy,?_,?_,?_⟩
  · obtain ⟨p,hp,ha⟩ := a.vertical
    obtain ⟨p₁,hp₁,hb⟩ := b.vertical
    refine ⟨p-p₁,sub_ok hp hp₁,?_⟩
    simp only [Jet.minus]
    linear_combination ha - hb
  · obtain ⟨p,q,hp,hq,ha⟩ := a.first
    obtain ⟨p₁,q₁,hp₁,hq₁,hb⟩ := b.first
    refine ⟨p-p₁,q-q₁,sub_ok hp hp₁,sub_ok hq hq₁,?_⟩
    simp only [Jet.minus]
    linear_combination ha - hb
  · obtain ⟨p,q,u,hp,hq,hu,ha⟩ := a.second
    obtain ⟨p₁,q₁,u₁,hp₁,hq₁,hu₁,hb⟩ := b.second
    refine ⟨p-p₁,q-q₁,u-u₁,sub_ok hp hp₁,sub_ok hq hq₁,sub_ok hu hu₁,?_⟩
    simp only [Jet.minus]
    linear_combination ha - hb

lemma neg (a : Controls A f g h r x y) :
    Controls (A.neg) (f.neg) (-g) (-h) r x y := by
  refine ⟨neg_ok a.base,neg_ok a.far,neg_ok a.shift,
    neg_ok a.dx,neg_ok a.dy,?_,?_,?_⟩
  · obtain ⟨p,hp,ha⟩ := a.vertical
    refine ⟨-p,neg_ok hp,?_⟩
    simp only [Jet.neg]
    linear_combination -ha
  · obtain ⟨p,q,hp,hq,ha⟩ := a.first
    refine ⟨-p,-q,neg_ok hp,neg_ok hq,?_⟩
    simp only [Jet.neg]
    linear_combination -ha
  · obtain ⟨p,q,u,hp,hq,hu,ha⟩ := a.second
    refine ⟨-p,-q,-u,neg_ok hp,neg_ok hq,neg_ok hu,?_⟩
    simp only [Jet.neg]
    linear_combination -ha

end Controls
end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
