module

public import ThreeBody.SpatialVirial

/-! # Separating the radial and rotational parts of the kinetic energy -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def reserve (J : ℝ) (x y : E) := J^2 / (2*(1+8*‖x‖^2*‖y‖^2))

lemma reserve_pos {J : ℝ} (hJ : J ≠ 0) (x y : E) : 0 < reserve J x y := by
  unfold reserve
  positivity

theorem spin_gap (P : Euler.Path E) (x y : E) (hI : 0 < P.I t) :
    (P.radial t)^2 + 2*reserve (spin P x y t) x y ≤ P.I t * P.energy2 t := by
  let c := P.radial t / P.I t
  let W : Euler.Path E :=
    ⟨P.x, P.y, fun u => P.v u - c • P.x u, fun u => P.w u - c • P.y u⟩
  have hs : spin W x y t = spin P x y t := by
    simp only [spin,W,inner_sub_left,real_inner_smul_left]
    ring
  have hv : W.energy2 t = P.energy2 t - 2*c*P.radial t + c^2*P.I t := by
    simp only [Euler.Path.energy2,Euler.Path.I,Euler.Path.radial,W,
      norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,real_inner_comm (P.v t) (P.x t),
      real_inner_comm (P.w t) (P.y t)]
    ring
  have hu : P.I t * W.energy2 t = P.I t * P.energy2 t - (P.radial t)^2 := by
    rw [hv]
    unfold c
    field_simp
    ring
  have hk := Sundman.spin_bound W x y t
  rw [hs, mul_assoc,show W.I t = P.I t from rfl,hu] at hk
  unfold reserve
  rw [← le_sub_iff_add_le',← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hk]

theorem sundman (M : Masses) (Q V : Bodies E) (x y : E) (hI : 0 < M.spread Q) :
    (M.relative Q V)^2 + 2*reserve (M.angular Q V x y) x y ≤ M.spread Q * M.spread V := by
  obtain ⟨F,hf⟩ := M.exists_euler
  let P := massColumns F (fun _ => Q) (fun _ => V)
  rw [M.spread_eq hf] at hI
  rw [M.angular_eq hf (fun _ => Q) (fun _ => V) x y 0,M.spread_eq hf,
      M.spread_eq hf,M.relative_eq hf]
  exact spin_gap P x y (t := 0) hI

end Horizon

end ThreeBody.Space
