module

public import ThreeBody.CoastTube
public import ThreeBody.GrowingLineup

/-! # Force bounds for the expanding scalene example with gravitational constant one -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Growing
open Scalene (Plane xy)
abbrev system := body 1 one_pos

def track (t : ℝ) := coast startQ startV t

lemma moving_apart {x u : Plane} (h : 0 ≤ ⟪x,u⟫) (ht : 0 ≤ t) :
    ‖x‖ ≤ ‖x+t • u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right]
  linarith only [mul_nonneg ht h,sq_nonneg ‖t • u‖]

lemma lower (ht : 0 ≤ t) :
    20 ≤ ‖(track t).2.1-(track t).1‖ ∧ 51 ≤ ‖(track t).2.2-(track t).2.1‖ ∧
      37 ≤ ‖(track t).2.2-(track t).1‖ := by
  obtain ⟨_,ha,hb,hc⟩ := geometry
  have hh {a b u w : Plane} {r : ℝ} (he : ‖a-b‖^2 = r^2) (hp : 0 ≤ ⟪a-b,u-w⟫) :
      r ≤ ‖a+t • u-(b+t • w)‖ := by
    rw [show a+t • u-(b+t • w) = a-b+t • (u-w) by module]
    exact (le_of_sq_le_sq he.ge (norm_nonneg _)).trans (moving_apart hp ht)
  unfold d12 at ha
  unfold d23 at hb
  unfold d13 at hc
  simp only [track,coast,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  refine ⟨hh ha ?_,hh hb ?_,hh hc ?_⟩ <;>
    norm_num [startQ,startV,xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]

variable {P : Bodies Plane}

theorem clear (ht : 0 ≤ t) (h : ‖P-track t‖ < 1/200) :
    19 ≤ ‖P.2.1-P.1‖ ∧ 50 ≤ ‖P.2.2-P.2.1‖ ∧ 36 ≤ ‖P.2.2-P.1‖ := by
  simp only [Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub] at h
  have hh {x y a b : Plane} {r : ℝ} (hx : ‖x-a‖ < 1/200) (hy : ‖y-b‖ < 1/200)
      (hp : r ≤ ‖a-b‖) : r-1 ≤ ‖x-y‖ := by
    have hw := abs_norm_sub_norm_le (x-y) (a-b)
    rw [show x-y-(a-b) = x-a-(y-b) by abel] at hw
    linarith only [hx,hy,hp,(abs_le.mp (hw.trans (norm_sub_le _ _))).1]
  obtain ⟨ha,hb,hc⟩ := lower ht
  exact ⟨by linarith only [hh h.2.1 h.1 ha],by linarith only [hh h.2.2 h.2.1 hb],
    by linarith only [hh h.2.2 h.1 hc]⟩

lemma force_bound {x : Plane} (hr : 0 < r) (h : r ≤ ‖x‖) :
    ‖pull x‖ ≤ 1/r^2 := by
  have hp := hr.trans_le h
  rw [pull,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [pow_le_pow_left₀ hr.le h 2]

theorem little_pull (ht : 0 ≤ t) (h : ‖P-track t‖ < 1/200) :
    ‖system.accel P‖ ≤ 1/100 := by
  obtain ⟨ha,hb,hc⟩ := clear ht h
  have hu := force_bound (by norm_num) ha
  have hv := force_bound (by norm_num) hb
  have hw := force_bound (by norm_num) hc
  simp only [Masses.accel,system,body,one_smul,Prod.norm_def,max_le_iff]
  refine ⟨(norm_add_le _ _).trans ?_,(norm_sub_le _ _).trans ?_,(norm_sub_le _ _).trans ?_⟩ <;>
    norm_num [norm_smul] <;> linarith only [hu,hv,hw]

theorem close {p w : ℝ → Bodies Plane} (H : Alignment system T p w)
    (hp : p 0 = startQ) (hw : w 0 = startV) (ht : T < 1) :
    ∀ s ∈ Icc 0 T, ‖p s-track s‖ < 1/200 := by
  have h := H.coast_tube (by norm_num : (0:ℝ) < 1/200) (by norm_num : (0:ℝ) ≤ 1/100)
    (by nlinarith only [H.time,ht]) (fun s hs P h => little_pull hs.1 (by rwa [hp,hw] at h))
  rw [hp,hw] at h
  exact h

end Growing

end ThreeBody.Release
