/-! ## The moving lower bound and continuation -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d t T : ℝ} {z : ℝ → State E}

/-- We do not assume collision avoidance for the finite arc. -/
structure Arc (M : Masses) (P V : Triple3) (T : ℝ) (z : ℝ → State E) : Prop where
  nonneg : 0 ≤ T
  start : z 0 = (P,V)
  law : ∀ u ∈ Icc 0 T, HasDerivAt z (field M (z u)) u

/-- If all gaps exceed d(1+s) up to time t, integrate A/(1+s)² twice. -/
lemma Arc.errors (g : Arc M P V T z) (hd : 0 < d) (ht : t ∈ Icc 0 T)
    (prior : ∀ s ∈ Ico 0 t, d*(1+s) < gap (z s).1) :
    ‖(z t).2 - V‖ ≤ cost M d ∧ ‖(z t).1 - t • V - P‖ ≤ cost M d*t := by
  let A := cost M d
  have body (s) (hs : s ∈ Icc 0 t) := g.law s ⟨hs.1,hs.2.trans ht.2⟩
  have hv (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => (z x).2 - V) (M.accel (z s).1) s :=
    (body s hs).snd.sub_const V
  have major (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => A - A/(1+x)) (A/(1+s)^2) s := by
    have hp : 0 < 1+s := by linarith only [hs.1]
    convert! ((hasDerivAt_const s A).div ((hasDerivAt_id' s).const_add 1) hp.ne').const_sub A using 1
    ring
  have acc (s) (hs : s ∈ Ico 0 t) : ‖M.accel (z s).1‖ ≤ A/(1+s)^2 := by
    have hp : 0 < 1+s := by linarith only [hs.1]
    refine (force M (mul_pos hd hp) (prior s hs).le).trans_eq ?_
    unfold A cost
    rw [mul_pow,← div_div]
    ring
  have v (s) (hs : s ∈ Icc 0 t) : ‖(z s).2 - V‖ ≤ A := by
    refine le_trans ?_ (sub_le_self A (div_nonneg (Scatter.nonneg M d) (show 0 ≤ 1+s by linarith only [hs.1])))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp [g.start]) (fun x hx => (major x hx).continuousAt.continuousWithinAt)
      (fun x hx => (major x (Ico_subset_Icc_self hx)).hasDerivWithinAt) acc hs
  refine ⟨v t (right_mem_Icc.mpr ht.1),?_⟩
  have hq (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => (z x).1 - x • V) ((z s).2 - V) s := by
    have h₁ : HasDerivAt (fun x => (z x).1) (z s).2 s := (body s hs).fst
    exact HasDerivAt.sub h₁ (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const V)
  simpa only [g.start,zero_smul,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hq x hx).hasDerivWithinAt)
      (fun x hx => v x (Ico_subset_Icc_self hx)) t (right_mem_Icc.mpr ht.1)

lemma Arc.stays (g : Arc M P V T z) (h : Swift M d P V) (ht : t ∈ Icc 0 T) :
    d*(1+t) < gap (z t).1 := by
  let p (s : ℝ) := gap (z s).1 - d*(1+s)
  have hc : ContinuousOn p (Icc 0 T) := by
    have a : ContinuousOn z (Icc 0 T) := fun s hs => (g.law s hs).continuousAt.continuousWithinAt
    exact (continuous_gap.comp_continuousOn a.fst).sub (by fun_prop)
  by_contra! hn
  obtain ⟨s,hs,he,before⟩ := first_zero hc
    (by simpa only [p,g.start,add_zero,mul_one,sub_pos] using h.initial) ht (sub_nonpos.mpr hn)
  have hx := (g.errors h.pos ⟨hs.1.le,hs.2⟩
    (fun x i => sub_pos.mp (before x i))).2
  have hk := nearby (z s).1 (P+s • V)
  rw [norm_sub_rev] at hk
  rw [sub_sub,add_comm (s • V)] at hx
  exact (h.free s).not_ge (hk.trans
    (add_le_add (sub_eq_zero.mp he).le (mul_le_mul_of_nonneg_left hx (by norm_num))))

lemma Arc.ordinary (g : Arc M P V T z) (h : Swift M d P V) (ht : t ∈ Icc 0 T) :
    Sundman.ordinary (z t).1 :=
  (positive _).mp ((mul_pos h.pos (by linarith only [ht.1])).trans (g.stays h ht))

/-- On a bounded time interval all endpoints lie in one compact set away
from collisions. Local existence there rules out a last continuation time. -/
theorem Swift.through (h : Swift M d P V) (L : ℝ) :
    ∃ t z, Arc M P V t z ∧ L < t := by
  have ho : Sundman.ordinary P := (positive _).mp (h.pos.trans h.initial)
  have start : ∃ t z, Arc M P V t z := by
    obtain ⟨t,ht,hf⟩ := flow_near (field_regular (V := V) M ho)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    obtain ⟨w,hw,hw'⟩ := hf.self_of_nhds
    exact ⟨t,w,ht.le,hw,fun s hs => (hw' s hs).2⟩
  let R := ‖P‖+(|L|+1)*(cost M d+‖V‖)
  let K := closedBall (0 : State E) R ∩ {y | d ≤ gap y.1}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_gap.comp continuous_fst))
  by_contra! done
  refine bounded_extension (L := L) hk start ?_ ?_
  · intro t w g
    have ht := done t w g
    have hend := right_mem_Icc.mpr g.nonneg
    obtain ⟨hv,hq⟩ := g.errors h.pos hend (fun _ hx => g.stays h (Ico_subset_Icc_self hx))
    refine ⟨ht,?_,le_trans ?_ (g.stays h hend).le⟩
    · rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      have ca := nonneg M d
      have hh := mul_le_mul_of_nonneg_right (ht.trans (le_abs_self L))
        (add_nonneg ca (norm_nonneg V))
      have h₁ := (norm_sub_norm_le ((w t).1 - t • V) P).trans hq
      have h₂ := norm_sub_norm_le (w t).1 (t • V)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg g.nonneg] at h₂
      unfold R
      constructor
      · linarith only [hh,h₁,h₂,ca,norm_nonneg V]
      · have hm := mul_nonneg (abs_nonneg L) (add_nonneg ca (norm_nonneg V))
        linarith only [hm,norm_nonneg P,(norm_sub_norm_le _ _).trans hv]
    · nlinarith only [mul_nonneg h.pos.le g.nonneg]
  · intro x hx
    have reg := (positive _).mp (h.pos.trans_le hx.2)
    obtain ⟨s,hs,hf⟩ := flow_near (field_regular (V := x.2) M reg)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    refine ⟨s,hs,?_⟩
    filter_upwards [hf] with y hy
    obtain ⟨u,hu,hu'⟩ := hy
    intro t w g e
    exact Or.inr ⟨splice w u t,add_nonneg g.nonneg hs.le,(before w u g.nonneg).trans g.start,
      fun _ i => splice_derivative i (hu.trans e.symm) g.law (fun v hv => (hu' v hv).2)⟩

end ThreeBody.Space.Sides.Scatter
end
end
