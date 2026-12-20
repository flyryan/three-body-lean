module

public import Tern.Inside

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

/-- The pair coefficient tends to 2/9, giving room below the
comparison exponent. -/
lemma bind_limit {f g:ℝ→V ℝ} (p:Look C z w g f Z W N A):
    Tendsto (Dune.bind C z) atTop (𝓝 (2/9)):=by
  obtain ⟨α,d,h,_,a⟩:=p.radius_data
  have e:PowerSeries.constantCoeff α=2/3:=by
    simpa only [map_mul,map_add,map_one,PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X,mul_zero,add_zero,one_mul] using
        congrArg (PowerSeries.constantCoeff (R:=ℝ)) h
  have t:=a.lim
  rw [map_mul,map_pow,PowerSeries.constantCoeff_C,e,show (1/2:ℝ)*(2/3)^2=2/9 by norm_num] at t
  exact t

/-- A simultaneous pointwise estimate at physical date s^3. -/
structure Bounds (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (q:ℝ→Row ι ℝ)
    (o i:ι) (D s:ℝ): Prop where
  outer : ∀ l r, ‖defect π Z b (q (s^3)) l r‖ ≤ D
  inner : s*‖defect π Z b (q (s^3)) o i‖ ≤ D

variable [Fintype ι]

lemma Bounds.max (h:Bounds π Z b q o i D s) :
    ‖q (s^3)-partner π Z b o (q (s^3))‖≤D:=by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h.outer o i))).mpr
  intro l
  rw [Pi.sub_apply,partner_error]
  exact h.outer o l

lemma outer_estimate (p:Exterior m I q v u) (e:Aligned π Z b q o i):
    ∀ᶠ s:ℝ in atTop,∀ l D,Bounds π Z b q o i D s →
      ‖outside m u π Z b o (q (s^3)) l‖ ≤ D/(24*s^7):=by
  apply eventually_all.mpr
  intro l
  obtain ⟨K,h,k⟩:=distant p e l
  filter_upwards [k,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (24*K)] with s a hs u₁ u₂ D H
  have d:= (norm_nonneg _).trans (H.outer o l)
  have f:24*K≤s^2:=u₂.trans (by nlinarith)
  calc
    _ ≤ K*D/s^9 := a.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.max h) (by positivity))
    _ = (24*K)*D/(24*s^9):=by ring
    _ ≤ s^2*D/(24*s^9):= by gcongr
    _ = _ := by field_simp

omit [Fintype ι] in
lemma inner_estimate {R:ℝ} (p:∀l,0<m l) (a:0<s) (r:0<R)
    (h:(m o+m i)*s^6/R^3 ≤ 1/4) (l k:ι)
    (t:Bounds π Z b q o i D s):
    ‖((portion m o i k-portion m o i l)*R⁻¹^3) • defect π Z b (q (s^3)) o i‖ ≤ D/(4*s^7):=by
  have e:=add_pos (p o) (p i)
  have d:0≤D:=(norm_nonneg _).trans (t.outer o i)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr r) 3)]
  calc
    _ ≤ (m o+m i)*R⁻¹^3 * (D/s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (portion_bound p o i l k)
        (by positivity)) ((le_div_iff₀' a).mpr t.inner) (norm_nonneg _) (by positivity)
    _ = ((m o+m i)*s^6/R^3)*D/s^7 := by field_simp
    _ ≤ 1/4*D/s^7 := by gcongr
    _ = _ := by ring

theorem contraction_force (p:Exterior m I q v u) (d:Twins m u o i j k π b)
    (e:Aligned π Z b q o i)
    (a:StudyView m u o i q v Z W N A):
    ∀ᶠ s:ℝ in atTop,∀ D,Bounds π Z b q o i D s → ∀ l r,
      ‖defect π Z b (Four.force m (q (s^3))) l r‖≤D/(3*s^7):=by
  have y:=(bind_limit a).eventually_le_const (show (2/9:ℝ)<1/4 by norm_num)
  filter_upwards [outer_estimate p e,y,Skiff.clock.eventually a.pos,
      eventually_gt_atTop (0:ℝ)] with s t g u₁ h D c l r
  rw [d.defect_acc]
  refine (norm_add_le _ _).trans ?_
  have z:=inner_estimate p.run.mass h u₁ g l r c
  refine (add_le_add z ((norm_sub_le _ _).trans (add_le_add (t r D c) (t l D c)))).trans ?_
  apply le_of_eq
  ring

end Tern
