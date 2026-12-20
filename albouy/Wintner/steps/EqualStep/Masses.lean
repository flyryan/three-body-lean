module

public import EqualStep.Spacing

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

def weights (r : ℝ) : Label→ℝ := ![63,22+63*r,63+22*r,63*r]

def radial (r : ℝ) : ℝ := 151*(1+r)/8

structure MassLaw (m : Label→ℝ) (ν σ A r : ℝ) : Prop where
  left : 0<A
  right : 0<r
  masses : ∀ i, m i=A*weights r i
  gravity : ν*|σ|^3=A*radial r

open Survey.Progression in
lemma Step.ratios (a : Step u x σ) (hc : Central m I q v u b ν) :
    63*m 1=63*m 3+22*m 0 ∧ 63*m 2=63*m 0+22*m 3 := by
  rw [←balanced, indexed]
  intro i
  rw [a.balance hc.inward,a.balance hc.inward]
  simp [idx]

set_option maxHeartbeats 700000 in
open Survey.Progression in
lemma Step.radial (a : Step u x σ) (hc : Central m I q v u b ν) :
    504*(ν*|σ|^3)=151*(m 0+m 3) := by
  obtain ⟨h,k⟩ := a.ratios hc
  have d := a.balance hc.inward 1
  norm_num [acceleration,Four.Label,Fin.sum_univ_succ,idx] at d
  linarith

lemma Step.law (a : Step u x σ) (hc : Central m I q v u b ν) :
    MassLaw m ν σ (m 0/63) (m 3/m 0) := by
  have u0 := hc.run.mass 0
  have u3 := hc.run.mass 3
  obtain ⟨h,k⟩ := a.ratios hc
  have l := a.radial hc
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [weights] <;> field_simp <;> linarith
  unfold EqualStep.radial
  field_simp
  linarith

lemma MassLaw.equal {A : ℝ} (d : MassLaw m ν σ A r) :
    r=1 ↔ m 0=m 3 := by
  rw [d.masses 0,d.masses 3,mul_right_inj' d.left.ne']
  norm_num [weights]

end EqualStep
