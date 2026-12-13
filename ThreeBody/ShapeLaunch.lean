module

public import ThreeBody.ShapeComparisonRate

/-! # A quantitative exclusion using the given velocities -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace ThreeBody
open Euler (Path)
open Round Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V Z : Bodies E} {F : Gaps} {T t L : ℝ}
variable {q v : ℝ → Bodies E} {b : E}

lemma Flight.drift_limit {ι : Type*} [Fintype ι] {P : Path E} {D : Euler ι}
    (H : Flight D T P) (u v : E) :
    Tendsto (P.drift u v) (𝓝[<] T) (𝓝 (P.drift u v T)) := by
  have hi := (H.xl.norm.pow 2).add (H.yl.norm.pow 2)
  have hc := H.pair_left (tendsto_const_nhds (x := u)) (tendsto_const_nhds (x := v))
  exact (H.radial_left.const_mul _).sub (hi.mul hc)

theorem Fall.shape_bound_at {a ρ : ℝ} (H : Fall M T q v) (hl : 1 ≤ L)
    (hb : 2*M.energyOf (q 0) (v 0)*√(M.spread (q 0)) ≤ (L-1)*kappa M)
    (ha₀ : a ≤ score (q 0)) (hρ : 0 < ρ) (hcost : cost L ρ ≤ multiplier a)
    (ht : t ∈ Ico 0 T) :
    M.light*ρ*(1-score (q t))*M.inward (q t) (v t) ≤ M.shapeRate (q t) (v t) := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨Z,hz,he⟩ := (H.rank 0 (left_mem_Ico.mpr H.time)).equilateral_exists
  let P := Fall.outward F T q v
  let u := (F.project Z).1
  let w := (F.project Z).2
  let j := Uniform.d12 Z
  have G : Flight F.frame T P := H.flight h
  have aux (r : ℝ) (hr : r ∈ Ioc 0 T) :
      M.light*ρ*Fall.missing T q r*P.radial r ≤ P.drift u w r/j := by
    rcases hr.2.eq_or_lt with rfl|h'
    · apply le_of_tendsto_of_tendsto
        ((H.missing_end.const_mul _).mul G.radial_left)
        ((G.drift_limit u w).div_const j)
      filter_upwards [Ioo_mem_nhdsLT H.time] with a ha
      exact H.rate_lower_at h hz he hl hb ha₀ hρ hcost ha
    exact H.rate_lower_at h hz he hl hb ha₀ hρ hcost ⟨hr.1,h'⟩
  have hr : T-t ∈ Ioc 0 T := ⟨sub_pos.mpr ht.2,sub_le_self T ht.1⟩
  have R : Flight F.frame (T-t) P := by
    rcases hr.2.eq_or_lt with hu|hu
    · rw [hu]
      exact G
    exact G.restrict ⟨hr.1,hu⟩
  have hx : P.x (T-t) = (F.project (q t)).1 := by simp [P,Fall.outward]
  have hy : P.y (T-t) = (F.project (q t)).2 := by simp [P,Fall.outward]
  have hv : F.project (v t) = (-P.v (T-t),-P.w (T-t)) := by simp [P,Fall.outward]
  have hu : P.drift u w (T-t) = j*M.shapeRate (q t) (v t) :=
    R.shape_rate h (H.rank _ ht) he hx hy hv
  have hd : P.radial (T-t) = M.inward (q t) (v t) := by
    simpa only [sub_sub_cancel] using (Fall.scalar_readings T q v h (T-t)).2.1
  have hh := aux _ hr
  rw [hu,mul_div_cancel_left₀ _ (ref_pos hz he).ne',hd,Fall.missing,sub_sub_cancel] at hh
  exact hh

theorem Fall.shape_bound (H : Fall M T q v) (hl : 1 ≤ L)
    (hb : 2*M.energyOf (q 0) (v 0)*√(M.spread (q 0)) ≤ (L-1)*kappa M)
    (ht : t ∈ Ico 0 T) :
    coeff M.light L*(1-score (q t))*M.inward (q t) (v t) ≤ M.shapeRate (q t) (v t) := by
  rw [base_coeff]
  exact H.shape_bound_at hl hb (score_range (H.rank _ (left_mem_Ico.mpr H.time))).1.le
    (div_pos one_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hl))) (base_cost hl) ht

/-- Necessary condition for a direct collapse, using just the launch. -/
theorem Collapse.quantitative (H : Collapse M Q b T V) :
    coeff M.light (M.shapeScale Q V)*(1-score Q)*M.inward Q V ≤ M.shapeRate Q V := by
  obtain ⟨_,q,v,A,rfl,rfl⟩ := H
  exact A.shape_bound (M.scale_ge _ _) (M.scale_bound _ _) (left_mem_Ico.mpr A.time)

/-- Rational in the data when the positions, velocities and masses
are rational and an energy upper bound of zero is available. -/
theorem Collapse.shape_speed (H : Collapse M Q b T V)
    (he : M.energyOf Q V ≤ 0) :
    M.light*(1-score Q)*M.inward Q V ≤ 4*M.shapeRate Q V := by
  have h := H.quantitative
  rw [Masses.scale_one he,coeff] at h
  linarith only [h]

end ThreeBody
