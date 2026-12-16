module

public import ThreeBody.SpatialSampleRivals

/-! # Models with opposite transverse velocity and a common six-number record -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Many (empty Units)
variable {y₀ : ℝ} {j : Data} {u₀ : Units M}

def Equal (M : Masses) := M.m₁=M.m₂ ∧ M.m₁=M.m₃

def MirrorPair (i j : Data) (m : ℕ) : Prop :=
  (∀ n≤m, i.coefficient n=j.coefficient n) ∧
    i.c16=j.c16 ∧ i.coefficient (m+1)≠j.coefficient (m+1)

def exampleRow (u₀ : Units M) (z y : ℝ) := u₀.row 0 4 z y

lemma first (u₀ : Units M) (hz : z^2≤1/4) (hy : y₀^2=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t, Many.Realizes M (exampleRow u₀ z y₀) X := by
  have hh : Possible (exampleRow u₀ z y₀) :=
    u₀.physical (by linarith only [hz]) (by norm_num) (by linarith only [hz,hy]) _
  filter_upwards [Resolution.at_scale hh (u₀.scale _ _ _ _)] with t ht
  obtain ⟨P,V,D,f,j⟩ := ht
  refine ⟨j.trial,rfl,⟨j.run.positive,j.hit,j.run.before⟩,j.global (by norm_num [exampleRow,
    Units.row]),?_,j.whole.signed.symm,funext j.whole.reads⟩
  rw [←j.whole.square,Lift.spin]
  norm_num [exampleRow,Units.row]

lemma end_eq (u₀ : Units M) (z : ℝ) :
    (exampleRow u₀ z 1).c16=(exampleRow u₀ z (-1)).c16 := by
  norm_num [Data.c16,exampleRow,Units.row]

lemma pairs_short (u₀ : Units M) :
    MirrorPair (exampleRow u₀ (1/2) 1) (exampleRow u₀ (1/2) (-1)) 12 := by
  refine ⟨?_,end_eq _ _,?_⟩
  · intro n hn
    interval_cases n <;> rfl
  change (exampleRow _ _ _).c13≠(exampleRow _ _ _).c13
  have hp := mul_pos u₀.cusp_pos u₀.pull_pos
  unfold Data.c13 exampleRow Units.row
  dsimp only
  intro he
  linarith only [he,hp]

lemma pairs_long (u₀ : Units M) (hm : M.m₂≠M.m₃) :
    MirrorPair (exampleRow u₀ 0 1) (exampleRow u₀ 0 (-1)) 14 := by
  refine ⟨?_,end_eq _ _,?_⟩
  · intro n hn
    interval_cases n <;> first | rfl | norm_num [Data.coefficient,Data.c13,
      exampleRow,Units.row]
  change (exampleRow _ _ _).c15≠(exampleRow _ _ _).c15
  have hp := mul_ne_zero (mul_ne_zero u₀.cusp_pos.ne' (u₀.skew_ne hm)) u₀.pull_pos.ne'
  unfold Data.c15 exampleRow Units.row
  dsimp only
  intro he
  apply hp
  linarith only [he]

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
