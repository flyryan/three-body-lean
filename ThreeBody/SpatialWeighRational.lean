module

public import ThreeBody.SpatialWeighDecode

/-! # Exact mass recovery with rational lengths and accelerations -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


namespace Rational

abbrev Data := ℚ × ℚ × ℚ

def lift (r : Data) : ℝ × ℝ × ℝ := (r.1,r.2.1,r.2.2)
def valid (r : Data) :=
  0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧
    r.1 < r.2.1+r.2.2 ∧ r.2.1 < r.2.2+r.1 ∧ r.2.2 < r.1+r.2.1 ∧
    ¬ (r.1=r.2.1 ∧ r.2.1=r.2.2)
instance valid_dec (r : Data) : Decidable (valid r) := by unfold valid; infer_instance

def entry (a b c : ℚ) :=
  a⁻¹ - (a^2+b^2-c^2)*b⁻¹^3/2 - (a^2+c^2-b^2)*c⁻¹^3/2

def one (a b c p q r : ℚ) :=
  let u := entry a b c
  let v := entry b c a
  let w := entry c a b
  ((v*w-b⁻¹*w-c⁻¹*v)*p+a⁻¹*w*q+a⁻¹*v*r) /
    (u*v*w-a⁻¹*v*w-b⁻¹*w*u-c⁻¹*u*v)

def read (r w : Data) : Data :=
  (one r.2.1 r.2.2 r.1 w.2.1 w.2.2 w.1,
   one r.2.2 r.1 r.2.1 w.2.2 w.1 w.2.1,
   one r.1 r.2.1 r.2.2 w.1 w.2.1 w.2.2)

def weigh (r α : Data) : Option Data :=
  if valid r then some (read r (r.1*α.1,r.2.1*α.2.1,r.2.2*α.2.2)) else none

lemma radius_cancel {a : ℚ} (ha : 0 < a) :
    (a:ℝ)^2 * cube ((a:ℝ)^2) = (a:ℝ)⁻¹ := by
  have h : 0 < (a:ℝ) := by exact_mod_cast ha
  rw [cube,Real.sqrt_sq h.le]
  field_simp

lemma entry_eq {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (entry a b c : ℝ) = impulse ((a:ℝ)^2) ((b:ℝ)^2) ((c:ℝ)^2) := by
  have h : 0 < (b:ℝ) := by exact_mod_cast hb
  have g : 0 < (c:ℝ) := by exact_mod_cast hc
  rw [impulse,response,radius_cancel ha]
  simp only [entry,cube,Real.sqrt_sq h.le,Real.sqrt_sq g.le]
  push_cast
  rfl

lemma one_eq {a b c p q r : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (one a b c p q r : ℝ) = solve ((a:ℝ)^2) ((b:ℝ)^2) ((c:ℝ)^2) p q r := by
  simp only [one,solve,determinant,radius_cancel ha,radius_cancel hb,radius_cancel hc]
  push_cast
  rw [entry_eq ha hb hc,entry_eq hb hc ha,entry_eq hc ha hb]

end Rational

end ThreeBody.Space.Weighing
