module

public import SideOrder.Kinematics

/-! # Newton’s equations for the three opposite sides -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

def F (M : Masses) (Q : Bodies Plane) := M.G * (‖rightGap Q‖^3)⁻¹
def U (M : Masses) (Q : Bodies Plane) := F M Q - F M (cycle (cycle Q))
def W (M : Masses) (Q : Bodies Plane) := F M (cycle (cycle Q)) - F M (cycle Q)
def C (M : Masses) (Q : Bodies Plane) := (M.m₂+M.m₃)*F M Q + M.m₁*F M (cycle Q)

lemma force (M : Masses) (Q : Bodies Plane) :
    rightGap (M.accel Q) = (-C M Q) • rightGap Q + (M.m₁ * W M Q) • leftGap Q := by
  simp only [C,W,F,cycle,rightGap,leftGap,Masses.accel,pull,norm_sub_rev Q.1 Q.2.2]
  module

lemma factors (M : Masses) (h : Sundman.ordinary Q) (ha : 0 < A Q) (hb : 0 < B Q) :
    0 < U M Q ∧ 0 < W M Q ∧ 0 < C M Q := by
  obtain ⟨hc,ha',hb'⟩ := Sundman.lengths h
  have ord {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a^2 < b^2) :
      M.G * (b^3)⁻¹ < M.G * (a^3)⁻¹ :=
    mul_lt_mul_of_pos_left ((inv_lt_inv₀ (by positivity : 0 < b^3) (by positivity)).2
      (pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 2 (by positivity) ab) a0.le (by decide))) M.grav
  simp only [U,W,C,F,cycle,rightGap,norm_sub_rev Q.1 Q.2.2,sub_pos]
  exact ⟨ord ha' hc (B_pos.mp hb),ord hc hb' (A_pos.mp ha),
    add_pos (mul_pos (add_pos M.h₂ M.h₃) (mul_pos M.grav (by positivity)))
      (mul_pos M.h₁ (mul_pos M.grav (by positivity)))⟩

lemma P_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => P σ (q s) (v s)) (-(M.m₁*W M (q t))*S σ (q t)) t := by
  convert! det_deriv σ (a_deriv h) (a_deriv k) using 1
  rw [force]
  simp only [S,det,leftGap,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma J_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => J σ (q s) (v s)) (-(M.m₂*U M (q t))*S σ (q t)) t := by
  have kv := cycle_deriv k
  rw [cycle_accel] at kv
  have e := P_deriv (q := fun s => cycle (q s)) (v := fun s => cycle (v s)) (M := Relabel.next M) σ (cycle_deriv h) kv
  rw [S_cycle] at e
  exact e

lemma K_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => K σ (q s) (v s)) (M.m₃*(U M (q t)+W M (q t))*S σ (q t)) t := by
  have kv := cycle_deriv k
  rw [cycle_accel] at kv
  have e := J_deriv (q := fun s => cycle (q s)) (v := fun s => cycle (v s)) (M := Relabel.next M) σ (cycle_deriv h) kv
  rw [S_cycle] at e
  convert! e using 1
  simp only [U,W,Relabel.next,cycle,F]
  ring

lemma R_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => R σ (q s) (v s))
      (S σ (v t) - C M (q t)*S σ (q t)) t := by
  convert! det_deriv σ (arms_deriv h).1 (a_deriv k) using 1
  rw [force]
  simp only [S,det,leftGap,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma cross (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q*S σ V - D σ Q V*R σ Q V =
      P σ Q V*K σ Q V - R σ Q V^2 := by
  unfold S D R P K det
  ring

end ThreeBody.Release.Planar
