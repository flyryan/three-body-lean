module

public import ThreeBody.SpatialBurrauVelocity

/-! # Inverse power bounds on a future interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  {F G H : ℝ → X} {A : ℝ → Y} {l m : ℝ → ℝ} {u₀ : X}

/-- An eventual bound by a constant times the specified inverse power.
Exponent zero stands for boundedness. -/
def Decay (n : ℕ) (F : ℝ → X) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ C/t^n

def Tracks (n : ℕ) (F G : ℝ → X) := Decay n (fun t => F t - G t)

lemma limited (h : ∀ᶠ t in atTop, ‖F t‖ ≤ b) : Decay 0 F := by
  refine ⟨max b 0,le_max_right _ _,?_⟩
  filter_upwards [h] with t ht
  simpa only [pow_zero,div_one] using ht.trans (le_max_left b 0)

lemma fixed (u : X) : Decay 0 (fun _ => u) :=
  limited (b:=‖u‖) (Eventually.of_forall (fun _ => le_rfl))

lemma Decay.zero (n : ℕ) : Decay n (fun _ => (0:X)) := by
  exact ⟨0,le_rfl,Eventually.of_forall (fun _ => by simp)⟩

lemma Decay.weaken (h : Decay n F) (hi : i ≤ n) : Decay i F := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with t ht h1
  have hp : 0 < t := zero_lt_one.trans_le h1
  exact ht.trans (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ h1 hi))

lemma Decay.bound (h : Decay n F) : Decay 0 F := h.weaken (Nat.zero_le _)

lemma Decay.dom (h : Decay n F) (hA : ∀ᶠ t in atTop, ‖A t‖ ≤ ‖F t‖) : Decay n A := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hA] with t ht ha
  exact ha.trans ht

lemma Decay.eq (h : Decay n F) (he : ∀ᶠ t in atTop, F t = G t) : Decay n G :=
  h.dom (he.mono fun _ ht => le_of_eq (congrArg norm ht.symm))

lemma Decay.add (h : Decay n F) (k : Decay n G) : Decay n (fun t => F t + G t) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,k] with t ht kt
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add ht kt)

lemma Decay.neg (h : Decay n F) : Decay n (fun t => -F t) :=
  h.dom (Eventually.of_forall (fun _ => (norm_neg _).le))

lemma Decay.sub (h : Decay n F) (k : Decay n G) : Decay n (fun t => F t - G t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma Decay.limit (h : Decay n F) (hn : n ≠ 0) : Tendsto F atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hC
      ((tendsto_pow_atTop hn).const_div_atTop C))

lemma Decay.linear (h : ∀ᶠ t in atTop, a*t ≤ l t ∧ ‖F t‖ ≤ b/(l t)^n)
    (ha : 0 < a) (hb : 0 ≤ b) : Decay n F := by
  refine ⟨b/a^n,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [div_div]
  exact ht.2.trans (by
    rw [← mul_pow]
    exact div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_left₀ (by positivity) ht.1 n))

end Tidal.Scattering

end ThreeBody.Space
