module

public import LineGuard.Labels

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
lemma flip_frame (a : Alignment u b 0 x y z α β γ) :
    Alignment u b 0 (-x) y (-z) α (-β) γ := by
  refine ⟨?_,?_,a.positive,?_,?_⟩
  · intro i j
    rw [a.line i j]
    simp only [Beam.angle,dotProduct_neg,smul_neg,←neg_smul,neg_sub_neg,neg_sub]
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=a.orthogonal
    exact ⟨by simp [h1],h2,by simp [h3],by simp [h4],by simp [h5],by simp [h6],
      by simp [h7]⟩
  · have hz (f : Row Label ℝ) (v : V ℝ) : axis f 0 (-v) = -axis f 0 v := by
      funext i;simp [axis]
    rw [hz,hz,a.along,smul_neg]
  · intro i j
    have e:=a.shear i j
    simp only [axis,dotProduct_neg] at e ⊢
    linear_combination -e

structure Oblique (u b : Row Label ℝ) (x y z : V ℝ) (σ α β γ j₂ j₃ : ℝ) : Prop
    extends Alignment u b 0 x y z α β γ, Graded u x σ j₂ j₃ where
  sign : 0≤β
  depth : ¬ ∃ k : ℝ, ∀ i, axis b 0 y i=k*sites j₂ j₃ i

lemma alignment_pos (a : Alignment u b 0 x y z α β γ) :
    ∃ x z β, 0≤β ∧ Alignment u b 0 x y z α β γ := by
  rcases le_total 0 β with h|h
  · exact ⟨_,_,_,h,a⟩
  · exact ⟨_,_,_,neg_nonneg.mpr h,flip_frame a⟩

lemma ordered_frame (hc : Central m I q v u b ν) (d : InOrder u j₂ j₃)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    ∃ x y z σ α β γ, Oblique u b x y z σ α β γ j₂ j₃ := by
  obtain ⟨β,o,x,y,z,α,γ,a⟩ := Firth.normalize hc.toSeparate hc.intercept flat
    hc.inward np 0 (d.straight hc.away)
  obtain ⟨x',z',β',nn,e⟩:=alignment_pos (move_frame a)
  have s := d.frame hc.away e.line e.orthogonal.en
  generalize (axis u 0 x' 1 / 2) = v₀ at s
  obtain ⟨i,j,w⟩:=Firth.section_area hc.toSeparate hc.intercept np e.line e.orthogonal 0
  refine ⟨_,_,_,_,_,_,_,e,s,nn,?_⟩
  rintro ⟨k,g⟩
  apply w
  simp only [area,e.along,Pi.smul_apply,smul_eq_mul,s.coord,g]
  ring

end LineGuard
