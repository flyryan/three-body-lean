module

public import ThreeBody.ClockOrder

/-! # The two initial scalars determine time and velocity at any energy -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


lemma expansion_obstruction {u h d : ℝ} (hu : 1 < u) (ht : u < 2)
    (he : T = u^3*S) (hk : h*S ≤ d) (hd : d < 0) :
    4*u*d - (3+u^4)*d + 6*T*(h-h/u^2) ≤ 0 := by
  have hp := one_pos.trans hu
  have hv : 0 < u^3-u := by
    nlinarith only [hp,mul_lt_mul_of_pos_right (one_lt_pow₀ hu (by decide : 2 ≠ 0)) hp]
  have hj : 0 < -u^3+5*u^2+5*u+3 := by
    linarith only [mul_lt_mul_of_pos_right ht (sq_pos_of_pos hp),sq_nonneg u,hp]
  have hL := mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.mpr hu) hj).le hd.le
  have hT : T*(h-h/u^2) = h*S*(u^3-u) := by rw [he]; field_simp
  linarith only [hT,hL,mul_le_mul_of_nonneg_right hk hv.le]

namespace Flight
variable (H : Flight D T P) (G : Flight D S Q)
include H G

/-- No common endpoint is necessary for this estimate. At the same negative
radial momentum and the same energy, any two flight times differ by a factor
strictly smaller than two. -/
theorem duration_bound (hd : P.radial T < 0) (hr : Q.radial S = P.radial T)
    (he : Q.h D S = P.h D T) : T < 2*S := by
  have hs := G.time
  obtain ⟨u,hu,ht⟩ := clock_root H.time (show 0 < 2*S by positivity)
  by_contra! h
  have h1 : 1 ≤ u := by
    by_contra! hl
    have h2 := pow_lt_one₀ hu.le hl (by decide : 3 ≠ 0)
    linarith only [ht,h,mul_lt_mul_of_pos_right h2 hs]
  have hv : u ≤ u^3 := by
    linarith only [mul_le_mul_of_nonneg_right
      (one_le_pow₀ h1 : 1 ≤ u^2) hu.le]
  have hw : 2*u^3*Q.valueAt D S ≤ P.valueAt D T := by
    unfold Path.valueAt
    rw [he,hr]
    have hb := mul_le_mul_of_nonpos_right (h1.trans hv) hd.le
    linarith only [hb,hd,congrArg (fun t => P.h D T*t) ht]
  have ha := H.universal_bound G hu ht
  have hg := mul_le_mul_of_nonneg_right hv G.positive_cost.le
  linarith only [ha,hg,hw,hd]

variable [Nonempty ι]

lemma pair_order (hx : Q.x S = P.x T) (hy : Q.y S = P.y T)
    (hr : Q.radial S = P.radial T) (he : Q.h D S = P.h D T) : T ≤ S := by
  by_contra! hs
  by_cases hd : 0 ≤ P.radial T
  · exact (H.ordered G hs hx hy hd).1.ne hr.symm
  have hneg := lt_of_not_ge hd
  obtain ⟨u,hu,ht⟩ := longer_root hs G.time
  have h2 := H.duration_bound G hneg hr he
  have hg : u < 2 := by
    by_contra! h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    linarith only [ht,h2,mul_le_mul_of_nonneg_right h3 G.time.le,G.time]
  have hk := G.spent_nonneg (right_mem_Icc.mpr G.time.le)
  unfold Path.spent at hk
  rw [hr,he] at hk
  have hf := (H.compare_scale G hu ht hx hy).2.1
  rw [he,hr] at hf
  exact hf.not_ge (expansion_obstruction hu hg ht (sub_nonneg.mp hk) hneg)

/-- The prescribed triangle, dilation and energy determine the time and
both terminal velocity columns. The energy can have either sign. -/
theorem pair_unique (hx : Q.x S = P.x T) (hy : Q.y S = P.y T)
    (hr : Q.radial S = P.radial T) (he : Q.h D S = P.h D T) :
    T = S ∧ Q.v S = P.v T ∧ Q.w S = P.w T := by
  have ht := le_antisymm (H.pair_order G hx hy hr he)
    (G.pair_order H hx.symm hy.symm hr.symm he.symm)
  subst S
  exact ⟨rfl,H.velocity_unique G hx hy⟩

theorem dilation_unique (hx : Q.x S = P.x T) (hy : Q.y S = P.y T)
    (hd : 0 ≤ P.radial T) (hr : Q.radial S = P.radial T) :
    T = S ∧ Q.v S = P.v T ∧ Q.w S = P.w T := by
  rcases lt_trichotomy T S with h|h|h
  · exact False.elim ((G.ordered H h hx.symm hy.symm (hr.symm ▸ hd)).1.ne hr)
  · subst S
    exact ⟨rfl,H.velocity_unique G hx hy⟩
  exact False.elim ((H.ordered G h hx hy hd).1.ne hr.symm)

theorem energy_unique (hx : Q.x S = P.x T) (hy : Q.y S = P.y T)
    (hp : 0 ≤ P.h D T) (he : Q.h D S = P.h D T) :
    T = S ∧ Q.v S = P.v T ∧ Q.w S = P.w T := by
  have hq : 0 ≤ Q.h D S := hp.trans_eq he.symm
  have dp : 0 ≤ P.radial T := (mul_nonneg hp H.time.le).trans (sub_nonneg.mp
    (H.spent_nonneg (right_mem_Icc.mpr H.time.le)))
  have dq : 0 ≤ Q.radial S := (mul_nonneg hq G.time.le).trans (sub_nonneg.mp
    (G.spent_nonneg (right_mem_Icc.mpr G.time.le)))
  rcases lt_trichotomy T S with h|h|h
  · exact False.elim (((G.ordered H h hx.symm hy.symm dq).2 hq).ne he)
  · subst S
    exact ⟨rfl,H.velocity_unique G hx hy⟩
  exact False.elim (((H.ordered G h hx hy dp).2 hp).ne he.symm)

end Flight

end ThreeBody
