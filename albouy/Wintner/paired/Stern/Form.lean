module

public import Stern.Edge

@[expose] public section
noncomputable section
namespace Stern
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {e f : Edge} {m s j u v:ℝ}
structure Stretch (j u v:ℝ) (e : Edge) : Prop extends e.Good where
  shift : e.x=j*e.a+v*e.b
  side : e.y=u*e.b

def base (m s:ℝ) (e f:Edge) := 3*((m+e.m)/e.r^3+f.m/s^3)
def cross (s:ℝ) (e:Edge) := 3*e.m*(1/e.r^3-1/s^3)
structure Pull (m s:ℝ) (e f:Edge) : Prop where
  along : e.x=base m s e f*e.a+cross s f*f.a
  across : e.y=base m s e f*e.b+cross s f*f.b

structure Fan (m s j u v:ℝ) (e f:Edge) : Prop where
  root : 0<m
  apart : 0<s
  live : e.a*f.b-e.b*f.a≠0
  one : Stretch j u v e
  two : Stretch j u v f
  left : Pull m s e f
  right : Pull m s f e
  tide : Signal e.path f.path e.weight e.a e.x f.weight f.a f.x u

lemma Fan.flip (h:Fan m s j u v e f) : Fan m s j u v f e :=
  ⟨h.root,h.apart,by have:=h.live;intro w;apply this;linarith,h.two,h.one,h.right,h.left,h.tide.swap⟩

lemma Fan.circle (h:Fan m s j u v e f) : ¬mixed e.path ↔ f.r=s := by
  have b:=h.apart
  have r:=h.two.length
  have p:=h.two.mass
  have w : e.det=cross s f*(e.a*f.b-e.b*f.a) := by
    unfold Edge.det;rw [h.left.along,h.left.across];ring
  rw [h.one.toGood.mixing,not_not,w,mul_eq_zero,or_iff_left h.live,cross,
    mul_eq_zero,or_iff_right (by positivity),sub_eq_zero]
  simp only [one_div,inv_inj]
  constructor
  · intro d
    have p':0<f.r^2+f.r*s+s^2:=by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (f.r-s)*(f.r^2+f.r*s+s^2)=0 by
      linarith)).resolve_right p'.ne')
  · intro d;rw [d]

lemma Fan.matching (h:Fan m s j u v e f) (a:mixed e.path) :
    e.path=f.path ∧ e.weight*e.a+f.weight*f.a=0 ∧ e.weight*e.x+f.weight*f.x=0 := by
  obtain ⟨k,p⟩:=h.one.toGood.active a h.one.side
  exact h.tide.matching a k p

end Stern
