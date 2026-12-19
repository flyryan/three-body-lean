module

public import Foam.Echo
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

abbrev TT := ℝ → ℝ → ℂ
abbrev Graph := ps → TT → Prop

def real (x : ℝ) : TT := fun _ _ => x
def point (b : ℂ) : TT := fun _ z => b+(z:ℂ)^2

/-- A derivative along the short complex ray ξ=b+u², with a free real parameter. -/
def Along (f g : TT) : Prop :=
  ∀ c : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, HasDerivAt (f c) (2*(u:ℂ)*g c u) u

def Same (f g : TT) : Prop := ∀ c : ℝ, f c =ᶠ[𝓝[>] 0] g c

variable {f g h l : TT}

namespace Along
lemma const (a : ℝ) : Along (real a) 0 := by
  intro c
  filter_upwards with u
  simp only [Pi.zero_apply,mul_zero]
  exact hasDerivAt_const u (a:ℂ)

lemma one : Along 1 0 := by
  rw [←show real 1=1 by ext c u; simp [real]]
  exact const 1

lemma zero : Along 0 0 := by
  rw [←show real 0=0 by ext c u; simp [real]]
  exact const 0

lemma add (a : Along f g) (b : Along h l) : Along (f+h) (g+l) := by
  intro c
  filter_upwards [a c,b c] with u d e
  simp only [Pi.add_apply,mul_add]
  exact d.add e

lemma neg (a : Along f g) : Along (-f) (-g) := by
  intro c
  filter_upwards [a c] with u d
  simp only [Pi.neg_apply,mul_neg]
  exact d.neg

lemma mul (a : Along f g) (b : Along h l) : Along (f*h) (g*h+f*l) := by
  intro c
  filter_upwards [a c,b c] with u d e
  simp only [Pi.mul_apply,Pi.add_apply]
  convert d.mul e using 1
  ring

end Along

lemma Same.add (a : Same f g) (b : Same h l) : Same (f+h) (g+l) :=
  fun c => (a c).add (b c)

lemma Same.mul (a : Same f g) (b : Same h l) : Same (f*h) (g*l) :=
  fun c => (a c).mul (b c)

lemma Same.refl (f : TT) : Same f f := fun _ => .rfl
lemma Same.symm (a : Same f g) : Same g f := fun c => (a c).symm
lemma Same.trans (a : Same f g) (b : Same g h) : Same f h := fun c => (a c).trans (b c)

end Reef
