module

public import Horizon.Edges

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

def constV (v : V ℝ) : V ps := fun i => pc (v i)
def ribbon (x a : V ℝ) : V ps := constV x-px • constV a

def Leads (q : ℝ → V ℝ) (u : V ps) := ∀ i, Head (fun t => q t i) (u i)

variable {q r v : ℝ → V ℝ} {x y z : V ps}

lemma Leads.dot (a : Leads q x) (b : Leads r y) :
    Head (fun t => q t ⬝ᵥ r t) (x ⬝ᵥ y) := by
  simp only [Matrix.vec3_dotProduct]
  exact (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

lemma Leads.cross (a : Leads q x) (b : Leads r y) :
    Leads (fun t => q t ⨯₃ r t) (x ⨯₃ y) := by
  intro i
  fin_cases i
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))

lemma Leads.det (a : Leads q x) (b : Leads r y) (c : Leads v z) :
    Head (fun t => tri (q t) (r t) (v t)) (tri x y z) :=
  a.dot (b.cross c)

lemma Head.zero {f : ℝ → ℝ} {s : ps} (h : Head f s) (k : ∀ᶠ t in atTop, f t=0) : s=0 := by
  simpa using (h.congr (g:=fun _ => 0) k).unique (head_const 0)

lemma const_dot (a b : V ℝ) : constV a ⬝ᵥ constV b=pc (a ⬝ᵥ b) := by
  simp [constV,Matrix.vec3_dotProduct]

lemma const_tri (a b c : V ℝ) :
    tri (constV a) (constV b) (constV c)=pc (tri a b c) := by
  have f : constV b ⨯₃ constV c=constV (b ⨯₃ c) := by
    funext i
    fin_cases i <;> simp [constV,cross_apply]
  rw [tri,tri,f,const_dot]

lemma constant_leads (a : V ℝ) : Leads (fun _ => a) (constV a) := fun i => head_const (a i)

lemma Leads.offset (a : Leads q x) (b : Leads r y) :
    Leads (fun t => q t-r t) (x-y) := fun i => (a i).sub (b i)

end Horizon
