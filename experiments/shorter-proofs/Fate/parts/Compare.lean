/-! ## Comparing two bounded remainders -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail

lemma right {R : ℝ → Prop} (h : ∀ᶠ x in atTop, R x) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ s in 𝓝[>] t, R s := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T] with t ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hT s (ht.trans (show t < s from hs).le)

variable {p F V : Scalar} {a b c e : ℝ}

/-- If F lies below the common inertia, then its acceleration cannot carry
a larger coefficient of the reciprocal radius than the exterior model. -/
theorem Model.upper (m : Model p a b) (low : ∀ᶠ t in atTop, F t ≤ p t)
    (d : ∀ᶠ t in atTop, HasDerivAt F (2 * V t) t ∧ ContinuousAt V t ∧
       ∀ᶠ s in 𝓝[>] t, ∃ w, c ≤ Real.sqrt (p s)*(w-a^2) ∧ HasDerivAt V w s) :
    c ≤ b := by
  by_contra! h
  obtain ⟨z,hz,hc⟩ := exists_between h
  obtain ⟨S,X,Y,C,good,lim⟩ := m.outer
  let K := |a|+1
  have hk : a < K := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  have kp : 0 < K := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have q : ∀ᶠ s : ℝ in atTop, 0 < s ∧ 0 < Real.sqrt (p s) ∧ Real.sqrt (p s) ≤ K*s ∧
      Real.sqrt (p s)*(Y s-a^2) < z ∧ HasDerivAt X (Y s) s := by
    filter_upwards [eventually_gt_atTop 0,m.grows.eventually (eventually_gt_atTop 0),
      m.slope.eventually (gt_mem_nhds hk),lim.eventually (gt_mem_nhds hz),good]
      with s hp hr ht hv g
    exact ⟨hp,hr,((div_lt_iff₀ hp).mp ht).le,hv,g.2.2.2⟩
  refine curvature (f := fun t => (F t-S t)/2) (v := fun t => V t-X t)
    (b := C/2) (div_pos (sub_pos.mpr hc) kp) ?_ ?_
  · filter_upwards [low,good] with t ht g
    linarith only [ht,g.2.1]
  filter_upwards [d,good,right q] with t hd g hq
  refine ⟨?_,hd.2.1.sub g.2.2.2.continuousAt,?_⟩
  · convert! (hd.1.fun_sub g.2.2.1).div_const 2 using 1
    ring
  filter_upwards [hd.2.2,hq] with s hs t₁
  obtain ⟨w,hw,hV⟩ := hs
  obtain ⟨hp,hr,ht,hv,hX⟩ := t₁
  refine ⟨w-Y s,?_,hV.fun_sub hX⟩
  have e : c-z < Real.sqrt (p s)*(w-Y s) := by linarith only [hv,hw]
  have h₀ : 0 < w-Y s := pos_of_mul_pos_right ((sub_pos.mpr hc).trans e) hr.le
  rw [div_div]
  exact (div_lt_iff₀ (mul_pos kp hp)).mpr (by
    linarith only [e,mul_le_mul_of_nonneg_right ht h₀.le])

lemma Model.compare (m : Model p a b) (n : Model p a c) : c ≤ b := by
  obtain ⟨F,V,W,C,d,l⟩ := n.outer
  by_contra! h
  obtain ⟨k,hk,hc⟩ := exists_between h
  refine hk.not_ge (m.upper (V := V) (d.mono fun t r => show F t ≤ p t from sub_nonneg.mp r.1) ?_)
  filter_upwards [d,right (d.and (l.eventually (lt_mem_nhds hc)))] with t g r
  exact ⟨g.2.2.1,g.2.2.2.continuousAt,r.mono fun s u => ⟨W s,u.2.le,u.1.2.2.2⟩⟩

theorem Model.unique (m : Model p a b) (n : Model p e c) : b = c := by
  obtain rfl := tendsto_nhds_unique m.slope n.slope
  exact le_antisymm (n.compare m) (m.compare n)

end ThreeBody.Space.Tail
end
end
