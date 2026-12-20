module

public import Stern.Mirror

@[expose] public section
noncomputable section
namespace Stern
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {e f : Edge} {m s j u v:ℝ}
lemma Fan.weights (h:Fan m s j u v e f) (a:mixed e.path) : e.m/e.r^3=f.m/f.r^3 := by
  have er:=h.one.length
  have fr:=h.two.length
  have z:e.a*e.b*f.r^2+f.a*f.b*e.r^2=0:=by
    rw [←h.one.size,←h.two.size]
    linear_combination (e.a*f.a+e.b*f.b)*h.mirror a
  have y:=(h.matching a).2.1
  unfold Edge.weight at y
  field_simp at y ⊢
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (e.m*f.r^3-e.r^3*f.m)*(e.a*e.b*f.r^2)=0 from ?_)).resolve_right
    (mul_ne_zero (h.along a).1 (by positivity))
  linear_combination y/3 - f.m*e.r^3*z

lemma Fan.diagonals (h:Fan m s j u v e f) (a:mixed e.path) :
    base m s e f=base m s f e := by
  have w:e.x*f.b-e.y*f.a+f.x*e.b-f.y*e.a=0:=by
    rw [h.one.shift,h.two.shift,h.skew a,h.one.side,h.two.side]
    linear_combination (j-u)*h.mirror a
  rw [h.left.along,h.left.across,h.right.along,h.right.across] at w
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (base m s e f-base m s f e)*(e.a*f.b-e.b*f.a)=0 by
    linear_combination w)).resolve_right h.live)

lemma Fan.balance (h:Fan m s j u v e f) (a:mixed e.path) :
    m/e.r^3-m/f.r^3=e.m/s^3-f.m/s^3 := by
  have d:=h.diagonals a
  simp only [base,add_div,h.weights a] at d
  linarith

end Stern
