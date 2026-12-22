module

public import LineGauge.Source

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
open EqualStep

def x (r : ℝ) : List4 := ![0,1,1+r,2+r]
def middle : List4 := ![0,1,1,0]
def step : List4 := ![0,0,1,1]

/-- In the second chart take the unique excluded line of the first chart. -/
def chart (b : Bool) (e : ℝ) : List4 := if b then middle else step+e • middle
def rest (b : Bool) : List4 := if b then step else middle

lemma centers (G : LineChart.Frame) (r : ℝ) (h : G.u=2+2*r) (v : G.v=G.u+2) :
    (1/2 : ℝ) • G.X = x r := by
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp [LineChart.Frame.X,sites,x,v,h] <;> ring

lemma split (r δ t : ℝ) :
    shape δ t= -((δ-t)/2) • x r + (( (2+r)*δ-r*t)/2) • step + ((δ-t)/2) • middle := by
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp [shape,x,step,middle] <;> ring

lemma move {r δ t : ℝ} {m : List4} (h : Spans m (x r) (shape δ t))
    (v : δ≠0 ∨ t≠0) : ∃ b e, (b=true → e=0) ∧ Spans m (x r) (chart b e) := by
  let k := (δ-t)/2
  let d := ((2+r)*δ-r*t)/2
  have w : shape δ t= -k • x r + d • step + k • middle := split r δ t
  by_cases f : d=0
  · have u : k≠0 := by
      intro q
      have j : δ=t := by unfold k at q;linarith
      unfold d at f
      rw [j] at f
      have a : t=0 := by linarith
      exact v.elim (fun y=>y (j.trans a)) (fun y=>y a)
    refine ⟨true,0,fun _=>rfl,Scale.direction h (a:= -k) u ?_⟩
    rw [w,f,zero_smul,add_zero]
    rfl
  refine ⟨false,k/d,by simp,Scale.direction h (a:= -k) f ?_⟩
  rw [w,chart,ite_eq_right (by decide),smul_add,smul_smul,mul_div_cancel₀ _ f,add_assoc]

end Rows

end
end LineGauge
