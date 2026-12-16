module

public import ThreeBody.SpatialParityVelocity

/-! # Four physical candidates with exactly the same six readings -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

variable {y' : ℝ}
def row₁ (u₀ : Units M) (ε z T : ℝ) := point u₀ (-ε) z 0 T
def row₂ (u₀ : Units M) (ε z T : ℝ) := point u₀ (-ε) (-z) 0 T
def row₃ (u₀ : Units M) (ε z' T y' : ℝ) := point u₀ ε z' y' T

lemma align {a v₀ v₁ u v' w' : ℝ} {u₁ : Units M}
    (he : (point u₁ a u v₀ T).c10=(point u₁ v' w' v₁ T).c10)
    (hf : (point u₁ a u v₀ T).c16=(point u₁ v' w' v₁ T).c16)
    (n : ℕ) (hn : n∈empty.rows) :
    (point u₁ a u v₀ T).coefficient n=(point u₁ v' w' v₁ T).coefficient n ∨ n=8 := by
  simp [empty,Prior.rows] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inl rfl
  · left
    simp only [Data.coefficient,Data.c6,point,Units.row,Units.speed]
    ring
  · exact .inr rfl
  · exact .inl he
  exact .inl hf

namespace Ready
variable (h : Ready u₀ ε z z' T y')
include h

lemma symmetric (n : ℕ) (hn : n∈empty.rows) :
    (row₁ u₀ ε z T).coefficient n=(row₂ u₀ ε z T).coefficient n := by
  have he : (row₁ u₀ ε z T).c10=(row₂ u₀ ε z T).c10 := by
    simp [row₁,row₂,point,Units.row,Data.c10,ContactSeries.second]
  have hf : (row₁ u₀ ε z T).c16=(row₂ u₀ ε z T).c16 := by
    have hh := opposite_cost u₀ ε z
    rw [h.tie,mul_zero] at hh
    unfold row₁ row₂ point
    rw [Units.identity,Units.identity,sub_eq_zero.mp hh]
    simp only [Units.slope,neg_sq]
  rcases align he hf n hn with he|rfl
  · exact he
  rfl

lemma crossing (n : ℕ) (hn : n∈empty.rows) :
    (row₁ u₀ ε z T).coefficient n=(row₃ u₀ ε z' T y').coefficient n := by
  have he : (row₁ u₀ ε z T).c10=(row₃ u₀ ε z' T y').c10 := by
    simp only [row₁,row₃,point,Units.row,Data.c10,ContactSeries.second,h.value,shift]
    have ht := u₀.pull_pos.ne'
    field_simp
    ring
  have hf : (row₁ u₀ ε z T).c16=(row₃ u₀ ε z' T y').c16 := by
    unfold row₁ row₃ point
    rw [Units.identity,Units.identity,h.agree,side]
    have ht := u₀.factor_pos.ne'
    field_simp
    ring
  rcases align he hf n hn with he|rfl
  · exact he
  simp only [row₁,row₃,point,Units.row,Data.coefficient,Data.c8,neg_sq]

end Ready

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
