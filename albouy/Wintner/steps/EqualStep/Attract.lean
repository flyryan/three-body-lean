module

public import EqualStep.Frame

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

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


open Survey.Progression in
lemma Step.attracts (hx : Step u x σ) (hm : ∀ i,0<m i) (k : Firth.CenteredLine m u r) :
    r<0 := by
  have e : Firth.CenteredLine m u (-(2*(-r/2))) := by
    rw [show -(2*(-r/2))=r by ring]
    exact k
  have b := hx.balance e 3
  norm_num [acceleration,Four.Label,Fin.sum_univ_succ,idx] at b
  have a : r * |σ|^3 < 0 := by linarith [hm 0,hm 1,hm 2,hm 3]
  have h:=abs_pos.mpr hx.ne
  exact neg_of_mul_neg_left a (by positivity)

theorem Spaced.central (d : Spaced u) (p : Separate m I q v u)
    (k : ¬Beam.Independent m u) : ∃ ν b, Central m I q v u b ν := by
  unfold Beam.Independent at k
  obtain ⟨r,h⟩:=not_not.mp k
  obtain ⟨x,y,z,l,g⟩:=(d.straight p.away).choose
  have hn:=(d.step p.away l g.en).attracts p.run.mass h
  obtain ⟨b,b₀⟩:=p.constant
  refine ⟨-r/2,b,p,by linarith,?_,b₀⟩
  rw [show -(2*(-r/2))=r by ring]
  exact h

end EqualStep
