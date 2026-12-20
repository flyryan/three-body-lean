module

public import LineGuard.Orbit
public import Horizon.Triple

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
section Algebra
variable {K : Type} [CommRing K]

def bracket (u v w : Label→K) := tri (Beam.cut id u) (Beam.cut id v) (Beam.cut id w)

lemma bracket_eq (u v w : Label→K) : bracket u v w =
    (u 1-u 0)*((v 2-v 0)*(w 3-w 0)-(v 3-v 0)*(w 2-w 0))+
    (u 2-u 0)*((v 3-v 0)*(w 1-w 0)-(v 1-v 0)*(w 3-w 0))+
    (u 3-u 0)*((v 1-v 0)*(w 2-w 0)-(v 2-v 0)*(w 1-w 0)) := by
  simp only [bracket,Beam.cut,tri,dotProduct,Fin.sum_univ_three]
  rfl

theorem slice_add (u v : Label→K) : Beam.cut id (u+v)=Beam.cut id u + Beam.cut id v := by
  funext i
  simp only [Beam.cut,Pi.add_apply];ring

theorem slice_sub (u v : Label→K) : Beam.cut id (u-v)=Beam.cut id u - Beam.cut id v := by
  funext i
  simp only [Beam.cut,Pi.sub_apply];ring

theorem slice_scale (u : Label→K) (a : K) : Beam.cut id (a • u)=a • Beam.cut id u := by
  funext i
  simp only [Beam.cut,Pi.smul_apply,smul_eq_mul,mul_sub]

theorem slice_zero : Beam.cut id (0 : Label→K)=0 := by funext i;simp [Beam.cut]

lemma bracket_zero₁ (u v : Label→K) : bracket 0 u v=0 := by simp [bracket,slice_zero]
lemma bracket_zero₂ (u v : Label→K) : bracket u 0 v=0 := by simp [bracket,slice_zero,tri]
lemma bracket_zero₃ (u v : Label→K) : bracket u v 0=0 := by simp [bracket,slice_zero,tri]

theorem shear (u v w : Label→K) (p β a : K) :
    bracket (u-β • (v-p • w)) (v-p • w) (w-a • (u-β • (v-p • w)))= bracket u v w := by
  let U := u-β • (v-p • w)
  let L := v-p • w
  change tri (Beam.cut id U) (Beam.cut id L) (Beam.cut id (w-a • U)) = _
  rw [slice_sub w (a • U),slice_scale U a,tri_sub₃,tri_mul₃,diag2,mul_zero,sub_zero]
  change tri (Beam.cut id (u-β • L)) (Beam.cut id L) (Beam.cut id w) = _
  rw [slice_sub,slice_scale,tri_sub₁,tri_mul₁,diag1,mul_zero,sub_zero]
  unfold L
  rw [slice_sub,slice_scale,tri_sub₂,tri_mul₂,diag3,mul_zero,sub_zero]
  rfl
end Algebra

end LineGuard
