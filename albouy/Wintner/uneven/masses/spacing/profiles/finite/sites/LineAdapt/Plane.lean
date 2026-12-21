module

public import LineAdapt.Map
public import LineBasis.Reduce

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open Four (Label)
open LineChart (List4)
open LineBasis (Axes)

/-- Physical masses and the chosen direction, with no scale fixed. -/
structure Site where
  G : LineChart.Frame
  m : List4 ℝ
  l : ℝ
  b : Bool
  t : ℝ

namespace Site
variable (S : Site)

def box := scene S.G S.b S.t S.m
def raw := S.box.start S.l

lemma unit : S.box.d*S.box.g-S.box.t*S.box.e=1 := by
  unfold box scene
  cases S.b <;> simp

def plane (d e : ℝ) (a : d≠0) (k : e≠0) : Axes :=
  ⟨S.m,S.G.u,S.G.v,d*S.box.d,d*S.box.t,e*S.box.e,e*S.box.g,
    S.l,S.G.first,S.G.last,by
      have w:=S.unit
      convert mul_ne_zero a k using 1
      linear_combination d*e*w⟩

variable {d e : ℝ} (a : d≠0) (k : e≠0)

lemma det : (S.plane d e a k).det=d*e := by
  unfold Axes.det
  simp only [plane]
  linear_combination d*e*S.unit

lemma column (y : List4 ℝ) : (S.plane d e a k).column y =
    triple (S.box.project y .first) (S.box.project y .second/d)
      (S.box.project y .third/e) := by
  rw [Axes.column,S.det]
  funext c
  cases c <;> simp only [plane,Diagram.project,Diagram.far,Diagram.mid,Diagram.lead,
    box,scene,Axes.rest,Axes.lead,triple] <;> field_simp

lemma slope (m : ℝ) (x y : ℝ) :
    EqualStep.shape (m*x) (m*y) = m • EqualStep.shape x y := by
  funext i
  fin_cases i <;> simp [EqualStep.shape]

lemma axis_one : (S.plane d e a k).T=d • arm S.b S.t :=
  slope d _ _

lemma axis_two : (S.plane d e a k).Z=e • side S.b :=
  slope e _ _

lemma rel (x y : List4 ℝ) (r : ℝ) (i j : Label) :
    Beam.rel x (r • y) i j=r*Beam.rel x y i j := by
  simp only [Beam.rel,Pi.smul_apply,smul_eq_mul]
  ring

lemma load (i j : ℕ) :
    Strait.mean S.m S.G.X (fun r s=>
      (Beam.rel S.G.X (S.plane d e a k).T r s)^i*
      (Beam.rel S.G.X (S.plane d e a k).Z r s)^j) =
    (d^i*e^j) • S.box.net i j := by
  rw [axis_one,axis_two,box,LineFold.direct]
  funext r
  simp only [Strait.mean,rel,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [mul_pow]
  ring

end Site

end

end LineAdapt
