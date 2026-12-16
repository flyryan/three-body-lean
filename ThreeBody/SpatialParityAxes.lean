module

public import ThreeBody.SpatialParityMirror

/-! # Matching the sixteenth coefficient for two opposite collision angles -/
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

def cancel (u₀ : Units M) (ε q : ℝ) :=
  21/2080*(u₀.skew^2+2*u₀.mix)*(63*q^2-70*q+15)+135/8008*ε^2*(5*q-3)

def shift (u₀ : Units M) (ε : ℝ) := 5*ε^3/(54*u₀.pull)

lemma mix_pos (u₀ : Units M) : 0<u₀.mix :=
  mul_pos (mul_pos (left_pos M) (right_pos M)) (pow_pos (div_pos u₀.small u₀.large) _)

lemma opposite_cost (u₀ : Units M) (ε z : ℝ) :
    u₀.cost (-ε) z-u₀.cost (-ε) (-z) =
      2*u₀.cusp*u₀.pull*u₀.skew*z*cancel u₀ ε (z^2) := by
  simp only [Units.cost,Units.row,Data.c16,cancel]
  ring

structure Axes (u₀ : Units M) (ε z z' : ℝ) : Prop where
  small : 0<ε
  left : 0<z
  right : 0<z'
  low : 1/4≤z^2
  high : z^2≤1/3
  gain : z^2<z'^2
  bound : z'^2<2/5
  value : z'^2=z^2+shift u₀ ε
  tie : cancel u₀ ε (z^2)=0

lemma axes (u₀ : Units M) : ∃ ε z z', Axes u₀ ε z z' := by
  have hl : Continuous (fun a => cancel u₀ a (1/4)) := by unfold cancel; fun_prop
  have hh : Continuous (shift u₀) := by unfold shift; fun_prop
  have ha : ∀ᶠ a in 𝓝 (0:ℝ), 0<cancel u₀ a (1/4) :=
    hl.continuousAt.eventually (lt_mem_nhds (by
      unfold cancel
      linarith only [mix_pos u₀,sq_nonneg u₀.skew]))
  have hb : ∀ᶠ a in 𝓝 (0:ℝ), shift u₀ a<1/20 :=
    hh.continuousAt.eventually (gt_mem_nhds (by norm_num [shift]))
  obtain ⟨ε,he,h₁,h₂⟩ := (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0) |>.and
    ((ha.and hb).filter_mono nhdsWithin_le_nhds)).exists
  change 0<ε at he
  have h₃ : cancel u₀ ε (1/3)<0 := by
    unfold cancel
    linarith only [mix_pos u₀,sq_nonneg u₀.skew,sq_nonneg ε]
  have hc : Continuous (cancel u₀ ε) := by unfold cancel; fun_prop
  obtain ⟨q,hq,hn⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/4≤1/3) hc.continuousOn
    (show (0:ℝ)∈Icc _ _ from ⟨h₃.le,h₁.le⟩)
  have hp : 0<q := lt_of_lt_of_le (by norm_num) hq.1
  have hs : 0<shift u₀ ε := by have := u₀.pull_pos; unfold shift; positivity
  have hr := Real.sq_sqrt hp.le
  have ht := Real.sq_sqrt (add_pos hp hs).le
  refine ⟨ε,Real.sqrt q,Real.sqrt (q+shift u₀ ε),he,by positivity,by positivity,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rw [hr]; exact hq.1 | rw [hr]; exact hq.2 | rw [hr,ht];exact lt_add_of_pos_right _ hs |
    rw [ht];linarith only [hq.2,h₂] | rw [ht,hr] | rwa [hr]

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
