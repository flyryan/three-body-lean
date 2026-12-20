module

public import VelocityTriangle.Regular

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

/-- Center of the rescaled singular force after the resonant correction. -/
def base (K:ℝ) (C L:Chart) (s:ℝ) : ℝ := K+s^4*extra C L s 0
@[simp] lemma base_zero (K:ℝ) (C L:Chart) : base K C L 0=K := by simp [base]
@[fun_prop] lemma base_cont (K:ℝ) (C L:Chart) : Continuous (base K C L) := by
  unfold base
  fun_prop

structure Radius (K a s:ℝ) : Prop where
  small : |s|^7≤K/200
  near : |a-K|≤K/200

lemma eventually_safe (C L:Chart) (p:0<K) :
    ∀ᶠ s in 𝓝 (0:ℝ), Radius K (base K C L s) s := by
  have u:∀ᶠ s:ℝ in 𝓝 0, |s|^7≤K/200 :=
    (show Continuous (fun s:ℝ=>|s|^7) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using (show 0<K/200 by positivity)))
  have v:∀ᶠ s:ℝ in 𝓝 0, |base K C L s-K|≤K/200 :=
    ((base_cont K C L).sub continuous_const).abs.continuousAt.eventually
      (ge_mem_nhds (by simpa using (show 0<K/200 by positivity)))
  exact (u.and v).mono fun _ w=>⟨w.1,w.2⟩

lemma Radius.pos (r:Radius K a s) (p:0<K) : 0<a := by
  linarith [(abs_le.mp r.near).1]

lemma Radius.close (r:Radius K a s) (p:0<K) (e:‖x‖≤1) :
    99*K/100 ≤ a+s^7*x 0 ∧ a+s^7*x 0 ≤ 101*K/100 ∧ 0<a+s^7*x 0 := by
  have z : |s^7*x 0| ≤ K/200 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (entry e)).trans r.small
  have w:=abs_le.mp r.near
  rw [abs_le] at z
  exact ⟨by linarith,by linarith,by linarith⟩

lemma near_bound (p:0<K) (l:Radius K a s) (d:9*‖D‖=2*K^3)
    (u:‖x‖≤1) (v:‖y‖≤1) :
    dist (close a D s x) (close a D s y) ≤ 19/40*dist x y := by
  obtain ⟨x1,x2,x3⟩:=l.close p u
  obtain ⟨y1,y2,y3⟩:=l.close p v
  have e: |y 0-x 0|≤dist x y := by
    rw [dist_comm,dist_eq_norm]
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (y-x) 0
  rw [close,close,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,secant (l.pos p) x3 y3,
    abs_mul,abs_of_pos (by positivity : 0<((a+s^7*x 0)+(a+s^7*y 0))/
        ((a+s^7*x 0)^2*(a+s^7*y 0)^2)),mul_right_comm]
  refine mul_le_mul ?_ e (abs_nonneg _) (by norm_num)
  calc
    _ ≤ (101*K/100+101*K/100)/((99*K/100)^2*(99*K/100)^2)*‖D‖ := by gcongr
    _ ≤ _ := by rw [show ‖D‖=2*K^3/9 by linarith only [d]]; field_simp;norm_num

end VelocityTriangle
