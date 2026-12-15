module

public import ThreeBody.SpaceFlyoutCoulombPrimitive

/-! # A periodic formula for the coefficient of the inverse cube -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Average (meanValue)

def fluctuation (P : ℝ → E) (T t : ℝ) : E := Average.primitive P t - t • meanValue P T

def primary (P : ℝ → E) (T : ℝ) : E := (-1/2:ℝ) • meanValue P T

def forcing (q : ℝ) (P₀ P₁ : ℝ → E) (T t : ℝ) :=
  P₁ t + (2*q) • primary P₀ T + (3:ℝ) • fluctuation P₀ T t

def secondary (q : ℝ) (P₀ P₁ : ℝ → E) (T t : ℝ) : E :=
  fluctuation P₀ T t - (1/3:ℝ) • meanValue (forcing q P₀ P₁ T) T

variable {P₀ P₁ : ℝ → E}

lemma fluctuation_rate (h₀ : Continuous P₀) (T t : ℝ) :
    HasDerivAt (fluctuation P₀ T) (P₀ t+(2:ℝ) • primary P₀ T) t := by
  rw [primary,smul_smul,show (2:ℝ)*(-1/2)= -1 by norm_num,neg_one_smul,←sub_eq_add_neg]
  simpa only [one_smul] using!
    (Average.slope h₀ t).sub ((hasDerivAt_id' t).smul_const (meanValue P₀ T))

lemma fluctuation_periodic (h₀ : Continuous P₀) (ht : 0 < T)
    (hp : Function.Periodic P₀ T) : Function.Periodic (fluctuation P₀ T) T := by
  intro t
  unfold fluctuation meanValue
  rw [add_smul,smul_inv_smul₀ ht.ne',←Average.cumulative h₀ hp t]
  abel

lemma secondary_law (q : ℝ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (ht : 0 < T)
    (hp : Function.Periodic P₀ T) (hr : Function.Periodic P₁ T) :
    Continuous (secondary q P₀ P₁ T) ∧ Function.Periodic (secondary q P₀ P₁ T) T ∧
    ∃ Y, Adjusted q (primary P₀ T) P₀ P₁ (secondary q P₀ P₁ T) Y := by
  have hf : Continuous (fluctuation P₀ T) :=
    continuous_iff_continuousAt.mpr fun t => (fluctuation_rate h₀ T t).continuousAt
  have hu := fluctuation_periodic h₀ ht hp
  have hc : Continuous (forcing q P₀ P₁ T) := by unfold forcing; fun_prop
  have hq : Function.Periodic (forcing q P₀ P₁ T) T := fun t => by
    unfold forcing
    rw [hr t,hu t]
  have hs : Continuous (secondary q P₀ P₁ T) := hf.sub continuous_const
  have hw : Function.Periodic (secondary q P₀ P₁ T) T := fun t => by
    unfold secondary
    rw [hu t]
  obtain ⟨Y,hy,hd⟩ := Average.remove_mean hc hq ht
  obtain ⟨b,_,hb⟩ := (hw.compact_of_continuous ht.ne' hs).exists_isMaxOn
    (range_nonempty _) continuous_norm.continuousOn
  refine ⟨hs,hw,Y,⟨‖b‖,fun t => hb (mem_range_self t)⟩,hy,?_,?_⟩
  · intro t
    exact (fluctuation_rate h₀ T t).sub_const _
  intro t
  convert! hd t using 1
  unfold secondary
  rw [show forcing q P₀ P₁ T t =
    P₁ t+(2*q) • primary P₀ T+(3:ℝ) • fluctuation P₀ T t from rfl]
  module

end Tidal.LongRange

end ThreeBody.Space
