module

public import ThreeBody.BrakeTrial
public import ThreeBody.FirstContact
public import ThreeBody.KeplerTimes

/-! # A strict upper bound on the first alignment time using only masses and release energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Sundman

def timeBound (M : Masses) (h : ℝ) := π*kappa M/(2*h*√h)

theorem timeBound_pos (M : Masses) {h : ℝ} (hh : 0 < h) : 0 < timeBound M h := by
  unfold timeBound
  have := kappa_pos M
  positivity

theorem timeBound_ref (M : Masses) {h : ℝ} (hh : 0 < h) :
    timeBound M h = (Arc.reference M hh).period/√2 := by
  simp only [timeBound,Arc.period,Arc.elapsed,Arc.reference,sin_two_pi,sub_zero,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hs : 0 < √h := by positivity
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma timer_finish {h k : ℝ} (hk : 0 < k) (hh : 0 < h)
    (ht : (k/h*√h)/(k/h)^2*T < π/2) : T < π*k/(2*h*√h) := by
  field_simp at ht ⊢
  linarith only [ht]

theorem Contact.time_lt (H : Contact M T q v) : T < timeBound M (M.binding (q 0)) := by
  obtain ⟨F,hf⟩ := M.exists_euler
  have hq := H.rank 0 (left_mem_Ico.mpr H.time)
  have hh := binding_pos M (ordinary_triangle M hq)
  obtain ⟨Z,hz,he⟩ := hq.equilateral_exists
  have ho := ordinary_triangle M hz
  have hk := at_equilateral M ho he
  rw [M.binding_eq hf,M.spread_eq hf] at hk
  obtain ⟨x,y,hx,hv,hs⟩ := Brake.trial_normalize (regular_columns F ho) hh hk
  have hp := kappa_pos M
  exact timer_finish hp hh ((H.arc hf).trial_time (H.column_rest F) hx
    (H.initial_energy hf) hv (by positivity) hs (by positivity)
    (by rw [mul_pow,sq_sqrt hh.le]))

theorem first_time_lt [CompleteSpace E] (M : Masses) (h : triangle Q) :
    horizon M Q < timeBound M (M.binding Q) := by
  obtain ⟨q,v,hq,H⟩ := first_contact M h
  simpa only [hq] using H.time_lt

end ThreeBody.Release
