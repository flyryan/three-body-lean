module

public import ThreeBody.EscapeOpenCenter

/-! # The physical zero-spin surface maps back into the lifted constraints -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace Projection
open Lift
variable {P : Start} {x u y v : ℂ}

lemma angular_value (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    (a b : ℝ) (x u y v i j : ℂ) :
    M.angular (assemble a x y) (assemble b u v) i j =
      M.m₁*(a*b)*cross i j*(cross x u/2 + 2/3*cross y v) := by
  rw [angular_eq_thirds h₂ h₃,base_eq,base_eq,minus_eq,minus_eq,plus_eq,plus_eq,
    cross_scale,cross_scale,cross_scale,← mul_add,← mul_add,angular_sum]
  ring

lemma zero_spin (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < length z) (hs : point a b z ∈ surface M E) : Lift.spin z = 0 := by
  have hh := hs.2.2.2.2 1 Complex.I
  rw [point,angular_value h₂ h₃,spin_recovered hl] at hh
  have hp : 0 < M.m₁*(a*b)*cross 1 Complex.I := by
    have := M.h₁
    rw [show cross 1 Complex.I = 1 by simp [cross]]
    positivity
  exact (mul_eq_zero.mp hh).resolve_left hp.ne'

def unitEnergy (x u y v : ℂ) : ℝ := ‖u‖^2/4 + ‖v‖^2/3 - ‖x‖⁻¹ -
    ‖y - (1/2:ℝ) • x‖⁻¹ - ‖y + (1/2:ℝ) • x‖⁻¹

lemma energy_value (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    {e : ℝ} (A : Scale M e E a b k) (x u y v : ℂ) :
    M.energyOf (assemble a x y) (assemble b u v) = M.G*M.m₁^2/a*unitEnergy x u y v := by
  rw [Masses.energyOf,kinetic_eq h₂ h₃ A.speed,binding_eq h₂ h₃ A.length,A.square,unitEnergy]
  ring

lemma same_energy (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    {e : ℝ} (A : Scale M e E a b k) (hl : 0 < length z) (hf : defect z = 1)
    (hs : point a b z ∈ surface M E) : Lift.energy z = e := by
  have hh := hs.2.2.2.1
  have he : unitEnergy (Lift.base z) (velocity z) (outer z) (Lift.speed z) = Lift.energy z :=
    energy_recovered hl hf
  rw [point,energy_value h₂ h₃ A,he,← A.energy] at hh
  have hg := M.grav
  have hm := M.h₁
  have ha := A.length
  exact mul_left_cancel₀ (by positivity : M.G*M.m₁^2/a ≠ 0) hh

lemma back (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁)
    {e : ℝ} (A : Scale M e E a b k)
    (hx : 0 < half (takeX a P.1)) (hs : P ∈ surface M E) :
    Lift.spin (decode a b P) = 0 ∧ defect (decode a b P) = 1 ∧
      Lift.energy (decode a b P) = e ∧ point a b (decode a b P) = P := by
  obtain ⟨hl,hf,he⟩ := decoded h₂ h₃ A.length A.speed hx hs
  have hr : point a b (decode a b P) ∈ surface M E := by rw [he]; exact hs
  exact ⟨zero_spin h₂ h₃ A.length A.speed hl hr,hf,same_energy h₂ h₃ A hl hf hr,he⟩

end Projection

end ThreeBody.Release.Escape
