/-! ## A radial comparison with no expansion of the position -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail
variable {r v w : Scalar} {k : ℝ}

lemma decreasing_limit (h : ∀ᶠ t in atTop, ∀ u ≥ t, v u ≤ v t)
    (b : ∀ᶠ t in atTop, k ≤ v t) :
    ∃ a, k ≤ a ∧ Tendsto v atTop (𝓝 a) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and b)
  let z : ℝ → ℝ := fun t => v (max T t)
  have anti : Antitone z := fun _ _ hxy => (hT _ (le_max_left _ _)).1 _ (max_le_max_left _ hxy)
  have hb : BddBelow (range z) := by
    refine ⟨k,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (hT _ (le_max_left _ _)).2
  have l : Tendsto v atTop (𝓝 (⨅ t, z t)) :=
    (tendsto_atTop_ciInf anti hb).congr' ((eventually_ge_atTop T).mono
      fun t ht => show v (max T t) = v t by rw [max_eq_right ht])
  exact ⟨_,ge_of_tendsto l b,l⟩

lemma decreasing {f : Scalar} (h : ∀ᶠ t in atTop, ∃ w < 0, HasDerivAt f w t) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f u ≤ f t := by
  have k : ∀ᶠ t in atTop, ∃ d > 0, HasDerivAt (fun x => -f x) d t := by
    filter_upwards [h] with t ht
    obtain ⟨w,hw,hf⟩ := ht
    exact ⟨-w,neg_pos.mpr hw,hf.neg⟩
  simpa only [neg_le_neg_iff] using rising k

/-- An unbounded radius with eventually negative second derivative has
a nonnegative limiting speed. The coefficient of 1/r in the squared speed
then follows by applying l'Hôpital once, before integrating in time. -/
theorem radial (hk : 0 < k) (hr : Tendsto r atTop atTop)
    (hd : ∀ᶠ t in atTop, HasDerivAt r (v t) t)
    (he : ∀ᶠ t in atTop, HasDerivAt v (w t) t)
    (hl : Tendsto (fun t => r t ^ 2*w t) atTop (𝓝 (-k))) :
    ∃ a, 0 ≤ a ∧ Tendsto v atTop (𝓝 a) ∧
      Tendsto (fun t => r t*(v t ^ 2-a^2)) atTop (𝓝 (2*k)) := by
  have pos := hr.eventually (eventually_gt_atTop 0)
  have neg : ∀ᶠ t in atTop, w t < 0 := by
    filter_upwards [hl.eventually (gt_mem_nhds (neg_neg_of_pos hk)),pos] with t ht h
    exact neg_of_mul_neg_right ht (sq_nonneg _)
  have down := decreasing ((neg.and he).mono fun t h => ⟨w t,h.1,h.2⟩)
  have plus : ∀ᶠ t in atTop, 0 < v t := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (he.and neg)
    filter_upwards [eventually_ge_atTop T] with t hTt
    by_contra! hn
    have m : StrictAntiOn v (Ici T) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
      · exact fun x hx => (hT x hx).1.continuousAt.continuousWithinAt
      intro x hx
      obtain ⟨hx,hneg⟩ := hT x (interior_subset hx)
      rwa [hx.deriv]
    have dn : ∀ᶠ u in atTop, ∃ z < 0, HasDerivAt r z u := by
      filter_upwards [hd,eventually_gt_atTop t] with u hu w
      exact ⟨_,(m hTt (hTt.trans w.le) w).trans_le hn,hu⟩
    obtain ⟨s,hs⟩ := (decreasing dn).exists
    obtain ⟨u,hu,hg⟩ := ((eventually_ge_atTop s).and (hr.eventually (eventually_gt_atTop (r s)))).exists
    exact hg.not_ge (hs u hu)
  obtain ⟨a,ha,limit⟩ := decreasing_limit down (plus.mono fun _ hp => hp.le)
  refine ⟨a,ha,limit,?_⟩
  have top : ∀ᶠ t in atTop, HasDerivAt (fun x => v x^2-a^2) (2*v t*w t) t := by
    filter_upwards [he] with t ht
    simpa using (ht.pow 2).sub_const (a^2)
  have bot : ∀ᶠ t in atTop, HasDerivAt (fun x => (r x)⁻¹) (-v t/r t^2) t :=
    (hd.and pos).mono fun _ h => h.1.inv h.2.ne'
  have nz : ∀ᶠ t in atTop, -v t/r t^2 ≠ 0 :=
    (plus.and pos).mono fun _ h => div_ne_zero (neg_ne_zero.mpr h.1.ne') (pow_ne_zero _ h.2.ne')
  have num : Tendsto (fun x => v x^2-a^2) atTop (𝓝 0) := by
    convert! (limit.pow 2).sub_const (a^2) using 2
    ring
  have ratio : Tendsto (fun t => (2*v t*w t)/(-v t/r t^2)) atTop (𝓝 (2*k)) := by
    have l : Tendsto (fun t => -2*(r t^2*w t)) atTop (𝓝 (2*k)) := by
      convert! hl.const_mul (-2) using 2
      ring
    apply l.congr'
    filter_upwards [pos,plus] with t ht hv
    field_simp
  apply (HasDerivAt.lhopital_zero_atTop top bot nz num
    (tendsto_inv_atTop_zero.comp hr) ratio).congr'
  exact Eventually.of_forall fun t => by simp only [div_inv_eq_mul,mul_comm]

end ThreeBody.Space.Tail
end
end
