module

public import ThreeBody.PowerKernels
public import ThreeBody.PowerEnergy

/-! # A bounded normalization of the speed and the moment clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {P : Track} {s lam Tmax δ t : ℝ} {n : ℕ}

/-- Q = 1 for an exact inverse-square fall. -/
def Q (P : Track) (s t : ℝ) := P.a t * (1 + P.u t ^ 2 / (2*s))

def rate (P : Track) (s : ℝ) (n : ℕ) (t : ℝ) :=
  P.f t * P.a t ^ n / (s * Q P s t ^ (n+2))

lemma Law.Q_pos (H : Law P) (hs : 0 < s) (ht : t ∈ Icc 0 P.T) :
    0 < Q P s t := by
  have := H.gap _ ht
  unfold Q
  positivity

lemma Bounds.Q_bounds (B : Bounds P s lam Tmax δ) (ht : t ∈ Icc 0 P.T) :
    1 - δ/s ≤ Q P s t ∧ Q P s t ≤ 1 + δ/s := by
  have hs := B.strength
  have hp := mul_nonneg B.tol (B.gap _ ht).le
  obtain ⟨hl,hu⟩ := B.energy ht
  unfold Q
  constructor <;> field_simp <;> linarith only [hl,hu,hp]

namespace Kernel
variable (K : Kernel n)

def clock (s v : ℝ) := (√(2*s) / s) * K.F (v / √(2*s))
def value (s : ℝ) := (√(2*s) / s) * K.mass

lemma clock_zero (s : ℝ) : K.clock s 0 = 0 := by simp [clock,K.zero]

lemma clock_deriv (hs : 0 < s) (v : ℝ) :
    HasDerivAt (K.clock s) (1 / (s * (1 + v^2 / (2*s))^(n+2))) v := by
  have hr : 0 < √(2*s) := by positivity
  have hd := ((K.derivative (v / √(2*s))).comp v
    ((hasDerivAt_id' v).div_const (√(2*s)))).const_mul (√(2*s) / s)
  convert! hd using 1
  rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*s)]
  field_simp

lemma clock_cont (hs : 0 < s) : Continuous (K.clock s) :=
  continuous_iff_continuousAt.mpr fun v => (K.clock_deriv hs v).continuousAt

lemma clock_limit (hs : 0 < s) : Tendsto (K.clock s) atTop (𝓝 (K.value s)) := by
  have h : Tendsto (fun v : ℝ => v / √(2*s)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  exact (K.limit.comp h).const_mul _

lemma along (hs : 0 < s) (H : Law P) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (fun z => K.clock s (P.u z)) (rate P s n t) t := by
  have ha := H.gap _ (Ioo_subset_Icc_self ht)
  have hd := (K.clock_deriv hs (P.u t)).comp t (H.du _ ht)
  convert! hd using 1
  unfold rate Q
  rw [mul_pow, pow_add (P.a t) n 2]
  field_simp

lemma sampled (hs : 0 < s) (H : Law P) :
    ∃ t ∈ Ioo 0 P.T, K.clock s (P.u P.T) = rate P s n t * P.T := by
  obtain ⟨t,ht,he⟩ := H.sample H.finish ((K.clock_cont hs).comp_continuousOn H.uc)
    (fun z hz => (K.along hs H hz).differentiableAt)
  have hd : HasDerivAt (K.clock s ∘ P.u) (rate P s n t) t := K.along hs H ht
  rw [hd.deriv] at he
  simp only [Function.comp_apply,H.rest,K.clock_zero,sub_zero] at he
  exact ⟨t,ht,he⟩

end Kernel

lemma time_value (hs : 0 < s) : elapsed.value s = π / (2 * √(2*s)) := by
  have hp : 0 < √(2*s) := by positivity
  unfold Kernel.value
  rw [show elapsed.mass = π / 4 by rfl]
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*s)]
  ring

end ThreeBody.Release.Power
