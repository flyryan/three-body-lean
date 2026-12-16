module

public import ThreeBody.SpatialTwoDozenBase

/-! # Matching the eighth and tenth coefficients with four sign choices -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

def orient (b : Bool) (x : ℝ) := if b then x else -x

lemma square (b : Bool) (x : ℝ) : orient b x ^ 2=x^2 := by
  cases b <;> simp [orient]

lemma sign_unique (hx : x₀≠0) (he : orient h₁ x₀=orient h₂ x₀) : h₁=h₂ := by
  cases h₁ <;> cases h₂ <;> simp [orient] at he ⊢ <;> exact hx (by linarith)

namespace Units
variable (u₀ : Units M)

def bend (ε : ℝ) (b : Bool) := orient b (ε/Real.sqrt u₀.cusp)
def axisSq (a : ℝ) := (1+5*a^3/(36*u₀.pull))/3
def cosine (a : ℝ) (b : Bool) := orient b (Real.sqrt (u₀.axisSq a))

lemma eighth (ε : ℝ) (b : Bool) : u₀.cusp*(u₀.bend ε b)^2/28=ε^2/28 := by
  rw [bend,square,div_pow,Real.sq_sqrt u₀.cusp_pos.le,
    mul_div_cancel₀ _ u₀.cusp_pos.ne']

lemma bending (he : 0<ε) (h : u₀.bend ε h₁=u₀.bend ε h₂) : h₁=h₂ :=
  sign_unique (div_pos he (Real.sqrt_pos.mpr u₀.cusp_pos)).ne' h

lemma cosine_sq (hp : 0<u₀.axisSq a) (h : Bool) : u₀.cosine a h ^2=u₀.axisSq a := by
  rw [cosine,square,Real.sq_sqrt hp.le]

lemma axis (hp : 0<u₀.axisSq a) (h : u₀.cosine a h₁=u₀.cosine a h₂) : h₁=h₂ :=
  sign_unique (Real.sqrt_pos.mpr hp).ne' h

def Interior (z : ℝ) : Prop := 1/5<z ∧ z<3/7

lemma window (b : Bool) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Interior (u₀.axisSq (u₀.bend ε b)) := by
  have hc : Continuous (fun ε => u₀.axisSq (u₀.bend ε b)) := by
    cases b <;> simp [axisSq,bend,orient] <;> fun_prop
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), Interior (u₀.axisSq (u₀.bend ε b)) :=
    hc.continuousAt.eventually (Ioo_mem_nhds (a:=(1:ℝ)/5) (b:=3/7)
      (by cases b <;> norm_num [axisSq,bend,orient])
      (by cases b <;> norm_num [axisSq,bend,orient]))
  exact h.filter_mono nhdsWithin_le_nhds

lemma tenth (hp : z^2=u₀.axisSq a) (v y : ℝ) : (u₀.row a v z y).c10=0 := by
  have ht := u₀.pull_pos.ne'
  simp only [Data.c10,row,ContactSeries.second,hp,axisSq]
  field_simp
  ring

end Units

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
