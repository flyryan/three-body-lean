module

public import Horizon.Implicit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {n : ℕ} {f g h : ℝ → ℝ}

/-- A scalar tail estimate using only pointwise differentiability. -/
theorem difference {b : ℝ} (d : ∀ t ≥ b, ∃ a r : ℝ,
    HasDerivAt f a t ∧ HasDerivAt g r t ∧ |a| ≤ r)
    {x y : ℝ} (e : b≤x) (l : x≤y) : |f y - f x| ≤ g y - g x := by
  have reg (t : ℝ) (p : t∈Ici b) :
      HasDerivAt f (deriv f t) t ∧ HasDerivAt g (deriv g t) t ∧
        |deriv f t| ≤ deriv g t := by
    obtain ⟨a,r,u,v,w⟩ := d t p
    rw [u.deriv,v.deriv]
    exact ⟨u,v,w⟩
  have s := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
    (f:=fun t => g t+f t) (f':=fun t => deriv g t+deriv f t)
    (fun t h => ((reg t h).2.1.add (reg t h).1).continuousAt.continuousWithinAt)
    (fun t h => ((reg t (interior_subset h)).2.1.add
      (reg t (interior_subset h)).1).hasDerivWithinAt)
    (fun t h => by linarith [(abs_le.mp (reg t (interior_subset h)).2.2).1])
    e (e.trans l) l
  have r := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
    (f:=fun t => g t-f t) (f':=fun t => deriv g t-deriv f t)
    (fun t h => ((reg t h).2.1.sub (reg t h).1).continuousAt.continuousWithinAt)
    (fun t h => ((reg t (interior_subset h)).2.1.sub
      (reg t (interior_subset h)).1).hasDerivWithinAt)
    (fun t h => sub_nonneg.mpr (abs_le.mp (reg t (interior_subset h)).2.2).2)
    e (e.trans l) l
  dsimp only at s r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma converge (l : Tendsto g atTop (𝓝 0))
    (d : ∀ᶠ t in atTop, ∃ a r : ℝ, HasDerivAt f a t ∧ HasDerivAt g r t ∧ |a|≤r) :
    ∃ a, Tendsto f atTop (𝓝 a) := by
  obtain ⟨b,h⟩ := eventually_atTop.1 d
  suffices Cauchy (Filter.map f atTop) from cauchy_iff_exists_le_nhds.mp this
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε p => ?_⟩
  obtain ⟨k,v⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp l (ε/2) (by positivity))
  refine ⟨f '' Ici (max b k),image_mem_map (Ici_mem_atTop _),?_⟩
  have claim (x y : ℝ) (a : max b k ≤ x) (t : x ≤ y) : dist (f x) (f y) < ε := by
    have bx := (le_max_left _ _).trans a
    have kx := (le_max_right _ _).trans a
    have m := v x kx
    have w := v y (kx.trans t)
    rw [Real.dist_eq,sub_zero,abs_lt] at m w
    rw [dist_comm,Real.dist_eq]
    exact (difference h bx t).trans_lt (by linarith)
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,t,rfl⟩
  rcases le_total x y with p | p
  · exact claim x y a p
  rw [dist_comm]
  exact claim y x t p

lemma rescale (t : ℝ) (ht : 0<t) (a r : ℝ) :
    HasDerivAt (fun x => a * x^r) (a*r*(t^r/t)) t := by
  have d := ((hasDerivAt_id' t).rpow_const (p:=r) (.inl ht.ne')).const_mul a
  simpa only [one_mul,Real.rpow_sub_one ht.ne',mul_assoc] using d

theorem integrated {r : ℝ} (p : 0 < r)
    (d : ∀ᶠ t in atTop, HasDerivAt f (h t) t)
    (k : Tendsto (fun t => t^r * (t * h t)) atTop (𝓝 0)) :
    ∃ a : ℝ, Tendsto (fun t => t^r * (f t - a)) atTop (𝓝 0) := by
  have cmp (ε : ℝ) (e : 0 < ε) : ∀ᶠ t in atTop, ∃ a b : ℝ, HasDerivAt f a t ∧
      HasDerivAt (fun x => -ε * x^(-r)) b t ∧ |a|≤b := by
    filter_upwards [d,eventually_gt_atTop 0,
      k.eventually (Metric.ball_mem_nhds 0 (show 0<ε*r by positivity))] with t u ht v
    refine ⟨_,_,u,rescale t ht (-ε) (-r),?_⟩
    rw [Real.dist_eq,sub_zero,abs_mul,abs_mul,abs_of_pos ht,
      abs_of_pos (Real.rpow_pos_of_pos ht _)] at v
    rw [Real.rpow_neg ht.le,neg_mul_neg]
    have a := Real.rpow_pos_of_pos ht r
    field_simp
    linarith
  have van (ε : ℝ) : Tendsto (fun x : ℝ => -ε * x^(-r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop p).const_mul (-ε)
  obtain ⟨a,l⟩ := converge (van 1) (cmp 1 one_pos)
  refine ⟨a,Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  obtain ⟨b,u⟩ := eventually_atTop.mp (cmp (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop b,eventually_gt_atTop 0] with t bt ht
  have r₁ := (l.sub_const (f t)).abs
  have r₂ := (van (ε/2)).sub_const (-(ε/2)*t^(-r))
  have v := le_of_tendsto_of_tendsto r₁ r₂ ((eventually_ge_atTop t).mono
    fun _ y => difference (g:=fun x => -(ε/2)*x^(-r)) u bt y)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _),abs_sub_comm]
  rw [zero_sub,neg_mul,neg_neg,Real.rpow_neg ht.le] at v
  calc
    _ ≤ t^r*((ε/2)*(t^r)⁻¹) := mul_le_mul_of_nonneg_left v (by positivity)
    _ = ε/2 := by have := Real.rpow_pos_of_pos ht r;field_simp
    _ < ε := half_lt_self e

end Horizon
