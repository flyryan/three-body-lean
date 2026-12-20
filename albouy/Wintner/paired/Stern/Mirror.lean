module

public import Stern.Form

@[expose] public section
noncomputable section
namespace Stern
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {e f : Edge} {m s j u v:ℝ}
lemma Stretch.active (g:Stretch j u v e) (h:mixed e.path) : e.b≠0 := by
  intro z;apply g.toGood.mixing.mp h;simp [Edge.det,g.side,z]

lemma Stretch.sign (g:Stretch j u v e) (h:mixed e.path) : 0 < e.weight*e.b := by
  have hm:=g.mass
  have hr:=g.length
  have b:=g.active h
  rw [Edge.weight,div_mul_eq_mul_div,mul_assoc,←sq];positivity

lemma Fan.skew (h:Fan m s j u v e f) (a:mixed e.path) : v=0 := by
  obtain ⟨p,q,r⟩:=h.matching a
  have t:=h.one.sign a
  have u:=h.two.sign (p ▸ a)
  have g:0<e.weight*e.b+f.weight*f.b:=add_pos t u
  rw [h.one.shift,h.two.shift] at r
  exact (mul_eq_zero.mp (show v*(e.weight*e.b+f.weight*f.b)=0 by
    linear_combination r-j*q)).resolve_right g.ne'

lemma Fan.along (h:Fan m s j u v e f) (a:mixed e.path) :
    e.a*e.b≠0 ∧ j-u≠0 := by
  have l : e.det= -(e.a*e.b)*(j-u) := by
    rw [Edge.det,h.one.shift,h.skew a,h.one.side];ring
  have := h.one.toGood.mixing.mp a
  rwa [l,mul_ne_zero_iff,neg_ne_zero] at this

lemma Fan.mirror (h:Fan m s j u v e f) (a:mixed e.path) : e.a*f.b+e.b*f.a=0 := by
  have t:=congrArg Prod.fst (h.matching a).1
  simp only [Edge.path,h.one.shift,h.one.side,h.two.shift,h.two.side,h.skew a] at t
  have er:=h.one.length
  have fr:=h.two.length
  field_simp at t
  rw [←h.one.size,←h.two.size] at t
  have y:(j-u)*(e.a*f.b-e.b*f.a)*(e.a*f.b+e.b*f.a)=0:=by
    linear_combination t
  exact (mul_eq_zero.mp y).resolve_left (mul_ne_zero (h.along a).2 h.live)

end Stern
