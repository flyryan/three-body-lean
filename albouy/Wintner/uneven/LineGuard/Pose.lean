module

public import LineGuard.Turned
public import EqualStep.Choice

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
structure Portrait (Y : Label→ℝ) (a b c p δ t : ℝ) : Prop where
  nz : c≠0
  eqn : ∀ i, Y i = c*(p*sites a b i+shape δ t i)

lemma Oblique.pose (d : Oblique u b x y z σ α β γ j₂ j₃) :
    ∃ p δ t, (δ≠0 ∨ t≠0) ∧ ∀ h : ℝ, h≠0 →
      Portrait (axis b 0 y) j₂ j₃ h⁻¹ (h*p) (h*δ) (h*t) := by
  let Y:=axis b 0 y
  let p:=Y 1/2
  let δ:=Y 2-p*j₂
  let t:=Y 3-p*j₃
  have h₀ : Y 0=0 := by simp [Y,axis]
  have w (i : Label) : Y i=p*sites j₂ j₃ i+shape δ t i := by
    fin_cases i <;> norm_num [sites,shape,δ,t,p,h₀]
  refine ⟨p,δ,t,?_,fun h hh=>⟨inv_ne_zero hh,fun i=>?_⟩⟩
  · by_contra! k
    apply d.depth
    use p
    intro i
    change Y i=_
    rw [w,k.1,k.2]
    fin_cases i <;> norm_num [shape]
  · change Y i=_
    have z₀ : shape (h*δ) (h*t) i=h*shape δ t i := by
      fin_cases i <;> norm_num [shape]
    rw [w,z₀]
    field_simp

lemma Oblique.initial (d : Oblique u b x y z σ α β γ j₂ j₃) (i : Label) :
    axis u 0 y i=0 ∧ axis u 0 z i=0 := by
  rw [axis,axis,d.step,smul_dotProduct,smul_dotProduct,
    d.orthogonal.ef,d.orthogonal.ez,smul_zero]
  exact ⟨rfl,rfl⟩

lemma Oblique.fore (d : Oblique u b x y z σ α β γ j₂ j₃) (i : Label) :
    axis b 0 x i=α*(σ*(sites j₂ j₃) i)+β*axis b 0 y i := by
  have e : ∀ (a : Row Label ℝ) (k : V ℝ), axis a 0 k 0=0 := by simp [axis]
  simpa only [e,sub_zero,d.coord] using d.shear i 0

variable (fr : Oblique u b x y z σ α β γ j₂ j₃) (e : Portrait (axis b 0 y) j₂ j₃ c p δ t)
include fr e

lemma Oblique.across (ν : ℝ) :
    (fun i => σ⁻¹ * (σ/c * shiftTerm ν (date ν σ α β c p) u b 0 x i)) =
      (fun i => β*shape δ t i) := by
  funext i
  dsimp only [shiftTerm,date]
  rw [fr.fore,e.eqn,fr.coord]
  field_simp [fr.ne,e.nz]
  ring

lemma Oblique.sideways (ν : ℝ) (a : ℝ) :
    (fun i => σ⁻¹ * (σ/c * shiftTerm ν a u b 0 y i)) =
      (fun i => p*(sites j₂ j₃) i+shape δ t i) := by
  funext i
  dsimp only [shiftTerm]
  rw [(fr.initial i).1,e.eqn]
  field_simp [fr.ne,e.nz]
  ring

lemma Oblique.above (ν : ℝ) (a : ℝ) :
    (fun i => σ⁻¹ / (σ/c*γ) * (σ/c * shiftTerm ν a u b 0 z i))=(sites j₂ j₃) := by
  funext i
  dsimp only [shiftTerm]
  rw [(fr.initial i).2,fr.along,Pi.smul_apply,smul_eq_mul,fr.coord]
  field_simp [fr.ne,e.nz,fr.positive.ne']
  ring

omit e in
lemma Oblique.axis_eq :
    (fun i => σ⁻¹ * axis u 0 x i)=(sites j₂ j₃) := by
  funext i
  rw [fr.coord,inv_mul_cancel_left₀ fr.ne]

end LineGuard
