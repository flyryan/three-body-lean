module

public import ParabolicEscape.Uniform

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
abbrev Chart := Fin 5 → ℝ
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}

def gain (K s x:ℝ) :=
  -(2*K+s^7*x)*x / (K^2*(K+s^7*x)^2)
def close (K:ℝ) (D:Chart) (s:ℝ) (x:Chart) :=
  gain K s (x 0) • D

lemma entry (h : ‖x‖ ≤ 1) : |x 0|≤1 := by
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans h

lemma safe (p:0<K) (l:|s|^7≤K/100) (e:‖x‖≤1) :
    99*K/100 ≤ K+s^7*x 0 ∧ K+s^7*x 0 ≤ 101*K/100 ∧ 0<K+s^7*x 0 := by
  have z : |s^7*x 0| ≤ K/100 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (entry e)).trans l
  rw [abs_le] at z
  exact ⟨by linarith,by linarith,by linarith⟩

lemma secant (p:0<K) (a:0<K+s^7*x 0) (b:0<K+s^7*y 0) :
    gain K s (x 0)-gain K s (y 0) =
      ((K+s^7*x 0)+(K+s^7*y 0))/((K+s^7*x 0)^2*(K+s^7*y 0)^2)*(y 0-x 0) := by
  unfold gain
  field_simp
  ring

lemma secant_bound (p:0<K) (l:|s|^7≤K/100) (d:9*‖D‖=2*K^3)
    (u:‖x‖≤1) (v:‖y‖≤1) :
    dist (close K D s x) (close K D s y) ≤ 19/40*dist x y := by
  obtain ⟨x1,x2,x3⟩:=safe p l u
  obtain ⟨y1,y2,y3⟩:=safe p l v
  have e: |y 0-x 0|≤dist x y := by
    rw [dist_comm,dist_eq_norm]
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (y-x) 0
  rw [close,close,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,secant p x3 y3,
    abs_mul,abs_of_pos (by positivity : 0<((K+s^7*x 0)+(K+s^7*y 0))/
        ((K+s^7*x 0)^2*(K+s^7*y 0)^2)),mul_right_comm]
  refine mul_le_mul ?_ e (abs_nonneg _) (by norm_num)
  calc
    _ ≤ (101*K/100+101*K/100)/((99*K/100)^2*(99*K/100)^2)*‖D‖ := by gcongr
    _ ≤ _ := by rw [show ‖D‖=2*K^3/9 by linarith only [d]]; field_simp;norm_num

end ParabolicEscape
