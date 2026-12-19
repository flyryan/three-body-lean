module

public import Reef.Plain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

lemma integral {f : ℝ → ℂ} (w : ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt f t) :
    ∃ g : ℝ → ℂ, ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt g (f t) t := by
  obtain ⟨b,m,p⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp w
  obtain ⟨a,l,r⟩ := exists_between (show 0<b from m)
  have i : a∈Ioo (0:ℝ) b := ⟨l,r⟩
  have g : ∀ x∈Ioo 0 b,ContinuousAt f x := fun _ e => p e
  refine ⟨fun x => ∫ u in a..x, f u,?_⟩
  filter_upwards [Ioo_mem_nhdsGT m] with t h
  apply intervalIntegral.integral_hasDerivAt_right _
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo g _ h) (g _ h)
  exact ContinuousOn.intervalIntegrable (fun u e => (g u
    (ordConnected_Ioo.uIcc_subset i h e)).continuousWithinAt)

variable {b : ℂ} {R : Graph} {f : ps} {a y : TT}
lemma Tape.primitive_path (u : Tape b R) (i : R f a) (c : ℝ) :
    ∃ g : ℝ → ℂ, ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),HasDerivAt g (2*(t:ℂ)*a c t) t := by
  obtain ⟨l,_,d⟩ := u.feed i
  refine integral (f:=fun t => 2*(t:ℂ)*a c t) ?_
  filter_upwards [d c] with t e
  exact (continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul e.continuousAt

lemma Tape.anti (u : Tape b R) (i : R f a) : ∃ z, Along z a := by
  choose g p using u.primitive_path i
  exact ⟨g,p⟩

def Drift (r : ℝ) (z : TT) : Prop :=
  ∀ c : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), z c t=z 0 t+c*(r:ℂ)

lemma Tape.shift (u : Tape b R) (i : R f a) (s : Static a) (r : ℝ) :
    ∃ z, Along z a ∧ Drift r z := by
  obtain ⟨g,p⟩ := u.primitive_path i 0
  refine ⟨fun c t => g t+(c:ℂ)*r,?_,?_⟩
  · intro c
    filter_upwards [p,s c] with t d e
    rw [e]
    exact d.add_const _
  · intro c
    filter_upwards with t
    simp

end Reef
