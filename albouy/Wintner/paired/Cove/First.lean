module

public import Cove.Cancel

@[expose] public section
noncomputable section
namespace Cove
open Set Filter Topology Brine Horizon Jetty Quay Moor Dune
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "hh" => (pc (1/2:ℝ))
variable {a b c h j k u M S t:ℝ} {e f:Stern.Edge} {X Y Z:Quay.Path}
variable {A B C F H P Q U V L R α β γ σ χ κ τ:ps} {n:ℕ}
open Stern

def Balanced (a b:ℝ) (e f:Edge) :=
  e.m=f.m ∧ (e.a=f.a ∧ e.b= -f.b ∨ e.a= -f.a ∧ e.b=f.b ∧ a=b)

lemma pair_alive (d:Fan M S j u t e f) (l:Room S e f)
    (x:e.a= -f.a) (y:e.b=f.b) (z:Safe e) :
    swell (beta e) (along e) (side e)≠0:=by
  have w:e.b≠0:=by
    intro w
    apply d.live
    rw [←y,w];ring
  intro n
  obtain ⟨p,q⟩:=root_test d.one.toGood z w n
  have i:=d.circle.mp fun k=>(d.one.toGood.mixing.mp k) q
  have m:=d.diagram.1.trans i
  unfold Room at l
  rw [←neg_eq_iff_eq_neg.mpr x,←y,←m] at l
  have a:=d.one.size
  nlinarith [sq_pos_of_ne_zero w]

lemma same_swell (l:e.r=f.r) (w:e.path=f.path)
    (x:e.a= -f.a) (y:e.b=f.b) (p:Stretch j u 0 e) (q:Stretch j u 0 f) :
    swell (beta e) (along e) (side e)=swell (beta f) (along f) (side f):=by
  simp only [swell,beta,along,side,p.shift,q.shift,p.side,q.side,x,y,l,w,
    zero_mul,add_zero,Reed.line_scale,map_neg]
  ring

lemma balance (d:Fan M S j u 0 e f) (l:Room S e f) (l₁:e.path=f.path)
    (p:Safe e) (g:γ≠0) (v:Mirror e f) (t₁:T₁ a b γ e+T₁ a b γ f=0):
    Balanced a b e f:=by
  refine ⟨v.1,?_⟩
  rcases v.2 with y|⟨x,y⟩
  · exact .inl y
  right;refine ⟨x,y,?_⟩
  have k:=same_swell d.diagram.1 l₁ x y d.one d.two
  unfold T₁ at t₁
  rw [←k,←v.1,←two_mul] at t₁
  have z:=(mul_eq_zero.mp ((mul_eq_zero.mp t₁).resolve_left two_ne)).resolve_right
    (pair_alive d l x y p)
  have i:=congrArg cc ((mul_eq_zero.mp z).resolve_right g)
  rw [PowerSeries.constantCoeff_C,map_zero] at i
  exact sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_left d.one.mass.ne')

lemma Site.mixed (r:Site X Y Z e f j u t h a b M γ) (d:Fan M S j u t e f)
    (l:Room S e f) (p:Horizon.mixed e.path) :
    Balanced a b e f:=by
  have g:=d.skew p
  subst t
  obtain ⟨i,y,_⟩:=d.matching p
  have n:=moment_of_weight d.one.toGood d.diagram.1 y
  have z:=sum_zero n d.diagram.1 i d.one d.two
  exact balance d l i r.one r.axis ⟨(d.twins p).2,d.reflected p⟩ (r.next z)

end Cove
