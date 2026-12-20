module

public import EqualStep.Masses
public import Firth.Picture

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

lemma Spaced.straight (w : Spaced u) (d : Apart u) : Straight u := by
  refine ⟨u 1-u 0,sub_ne_zero.mpr (d 1 0 (by decide)),fun i j => ⟨idx i-idx j,?_⟩⟩
  rw [←sub_sub_sub_cancel_right (u i) (u j) (u 0),w i,w j,sub_smul]

lemma move_frame (a : Alignment u b o x y z α β γ) : Alignment u b 0 x y z α β γ := by
  refine ⟨a.line,a.orthogonal,a.positive,?_,?_⟩
  · funext i
    rw [Pi.smul_apply,smul_eq_mul]
    change (b i-b 0) ⬝ᵥ z=γ*((u i-u 0) ⬝ᵥ x)
    rw [←axis_diff b o z 0 i,←axis_diff u o x 0 i,a.along]
    simp [mul_sub]
  · intro i j
    simpa only [axis_diff] using a.shear i j

def bend (u : Label→ℝ) := ¬ ∃ k : ℝ, ∀ i, u i=k*idx i

structure Tilted (u b : Row Label ℝ) (x y z : V ℝ) (σ α β γ : ℝ) : Prop
    extends Alignment u b 0 x y z α β γ, Step u x σ where
  depth : bend (axis b 0 y)

lemma Step.depth (s : Step u x σ) (e : Alignment u b 0 x y z α β γ)
    (a : ∃ i j, area 0 i j (axis b 0 y) (axis b 0 z)≠0) : bend (axis b 0 y) := by
  obtain ⟨i,j,w⟩ := a
  rintro ⟨k,g⟩
  apply w
  simp only [area,e.along,Pi.smul_apply,smul_eq_mul,s.coord,g]
  ring

lemma Central.tilted (hc : Central m I q v u b ν) (d : Spaced u)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    ∃ x y z σ α β γ, Tilted u b x y z σ α β γ := by
  obtain ⟨β,o,x,y,z,α,γ,a⟩ := Firth.normalize hc.toSeparate hc.intercept flat
    hc.inward np 0 (d.straight hc.away)
  have e := move_frame a
  have s := d.step hc.away a.line a.orthogonal.en
  have h := Firth.section_area hc.toSeparate hc.intercept np a.line a.orthogonal 0
  exact ⟨x,y,z,_,α,β,γ,e,s,s.depth e h⟩

end EqualStep
