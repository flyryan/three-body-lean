module

public import Jetty.Match

@[expose] public section
noncomputable section
namespace Stern
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
/-- Centre-to-single displacement in the limiting plane, with its variation along the leading logarithm. -/
structure Edge where
  m : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ

namespace Edge
variable (e : Edge)
def path : Profile := ((e.a*e.x+e.b*e.y)/e.r^2,(e.x^2+e.y^2)/e.r^2)
def weight := 3*e.m*e.b/e.r^5
def det := e.a*e.y-e.b*e.x
structure Good : Prop where
  mass : 0<e.m
  length : 0<e.r
  size : e.a^2+e.b^2=e.r^2

variable {e}

lemma Good.mixing (g:Good e) : mixed e.path ↔ e.det ≠ 0 := by
  have hr:=g.length
  have z : e.r^2*(e.x^2+e.y^2)-(e.a*e.x+e.b*e.y)^2=e.det^2:=by
    rw [←g.size];unfold det;ring
  unfold mixed path
  rw [←sq_pos_iff,←z]
  dsimp only
  field_simp
  constructor <;> intro h <;> linarith

lemma Good.active (g:Good e) (j:mixed e.path) {u : ℝ} (h:e.y=u*e.b) :
    e.weight≠0 ∧ ¬(e.a=0 ∧ e.x=0) := by
  have s:=(g.mixing).mp j
  have b : e.b≠0 := by
    intro z;apply s;simp [det,h,z]
  have hm:=g.mass
  have hr:=g.length
  refine ⟨by unfold weight;positivity,?_⟩
  rintro ⟨v,w⟩
  apply s;simp [det,v,w]

end Edge

end Stern
