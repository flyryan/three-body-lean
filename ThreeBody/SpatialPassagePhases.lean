module

public import ThreeBody.SpatialPassageApses

/-! # Bounds and actual speed limits along each fixed binary phase -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
lemma phases (ht : 0 < T) (t : ℝ) :
    Tendsto (fun n : ℕ => t + n • T) atTop atTop :=
  tendsto_atTop_add_const_left atTop t (periods ht)

lemma at_phase {R : Type} [NormedAddCommGroup R] {F Z : ℝ → R}
    (hp : Function.Periodic Z T) (ht : 0 < T) (t : ℝ)
    (hz : Tendsto (fun t => F t - Z t) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => F (t + n • T)) atTop (𝓝 (Z t)) := by
  simpa only [Function.comp_def,show ∀ n : ℕ, Z (t + n • T) = Z t from
    fun n => hp.nsmul n t,sub_add_cancel,zero_add] using!
    (hz.comp (phases ht t)).add_const (Z t)

variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

lemma readings (hu : Envelope M f a b) (t : ℝ) :
    -a ≤ energy M (X t) (Y t) ∧ ‖moment (X t) (Y t)‖ ≤ b := by
  have hx := at_phase (Z:=X) (fun s => (g.law.cycle s).1) g.law.duration t g.position
  have hy := at_phase (Z:=Y) (fun s => (g.law.cycle s).2) g.law.duration t g.velocity
  have hh := (phases g.law.duration t).eventually hu.2
  exact ⟨ge_of_tendsto (((hy.norm.pow 2).div_const 2).sub
      ((tendsto_const_nhds (x:=gm M)).div hx.norm (g.law.clear t).ne'))
        (hh.mono fun _ hs => hs.1),
    le_of_tendsto (Average.cross_cont.continuousAt.tendsto.comp
      (hx.prodMk_nhds hy)).norm (hh.mono fun _ hs => hs.2)⟩

lemma leaving_bound (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ 0)
    (hu : Envelope M f a b) : ‖W‖^2 ≤ 2*Beyond.ratio M*a := by
  have ha := mul_le_mul_of_nonneg_left (readings g hu 0).1 (Beyond.ratio_pos M).le
  linarith only [budget g he,ha]

lemma repeating_speed (k : ℝ) (i : Side)
    (hs : ∀ V, vector i V = Flyout.offset M V + k • pair V) (t : ℝ) :
    Tendsto (fun n : ℕ => rate f i (t+n • T)) atTop (𝓝 ‖W + k • Y t‖) :=
  at_phase (Z:=fun u => ‖W + k • Y u‖)
    (fun s => by dsimp only;rw [(g.law.cycle s).2])
    g.law.duration t (translate g k i hs)

end Tidal.Passage

end ThreeBody.Space
