module

public import ThreeBody.ReleaseFamily

/-! # Uniform control of the change in lengths between any two instants -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

lemma position_cost (hh : 0 < h) (ha : 0 ≤ a) (hw : a ≤ b) (hb : b ≤ P.T X) :
    leastMass M * dist (P.q X b) (P.q X a)^2 ≤
      2*(b-a)*(h*timeBound M h) := by
  rcases hw.eq_or_lt with he|he
  · simp [he]
  have hc : leastMass M * dist (P.q X b) (P.q X a)^2 ≤
      2*(b-a)*(M.binding (P.q X 0)*b) := by
    rcases hb.eq_or_lt with he'|he'
    · subst b
      exact (P.path X).to_end ⟨ha,he⟩
    rw [dist_eq_norm]
    exact (P.path X).displacement ha he he'
  rw [P.energy X] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb.trans (P.cap X).le) hh.le)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hw)))

lemma distance_cost (hh : 0 < h) (ha : a ∈ Icc 0 (P.T X)) (hb : b ∈ Icc 0 (P.T X)) :
    dist (distances (P.q X b)) (distances (P.q X a))^2 ≤ |b-a| * lengthCost M h := by
  have hc : leastMass M * dist (P.q X b) (P.q X a)^2 ≤
      2*|b-a| * (h*timeBound M h) := by
    rcases le_total a b with h₁|h₁
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact P.position_cost hh ha.1 h₁ hb.2
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁),dist_comm]
    exact P.position_cost hh hb.1 h₁ ha.2
  apply (pow_le_pow_left₀ dist_nonneg (lengths_lipschitz _ _) 2).trans
  rw [lengthCost,← mul_div_assoc,le_div_iff₀ (least_pos M)]
  linarith only [hc]

theorem fixed_limit [CompleteSpace E] (ht : t ∈ Ico 0 (P.T X)) :
    ContinuousAt (fun Y => P.q Y t) X := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    exact P.start.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε heps
  have hn : ∀ᶠ y in 𝓝 (phase (P.q X) (P.v X) t), dist y.1 (P.q X t) < ε :=
    Metric.tendsto_nhds.mp (continuous_fst.tendsto _) _ heps
  have hq := (P.path X).truncate ⟨he,ht.2⟩
  filter_upwards [(P.start.tendsto X).eventually (hq.track hn),
    (P.duration_continuous.tendsto X).eventually (lt_mem_nhds ht.2)] with Y hY hT
  obtain ⟨p,w,hp,G,hg⟩ := hY
  have ha := ((P.path Y).truncate ⟨he,hT⟩).agree G hp.symm
    (right_mem_Icc.mpr he.le) le_rfl
  change dist (P.q Y t) (P.q X t) < ε
  rw [show P.q Y t = p t from congrArg Prod.fst ha]
  exact hg

end Family

end Slice

end ThreeBody.Release
