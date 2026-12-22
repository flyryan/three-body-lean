/-! ## Two half lines give one solution on the whole real axis -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d : ℝ}

/-- Local uniqueness makes the solution on a longer interval an extension
of every shorter one. No choice of time mesh enters the result. -/
lemma Swift.future (h : Swift M d P V) :
    ∃ y : ℝ → State E, y 0 = (P,V) ∧ ∀ t : ℝ, 0 ≤ t →
      d*(1+t) < gap (y t).1 ∧ HasDerivWithinAt y (field M (y t)) (Ici 0) t := by
  choose T z arc large using h.through
  let y := fun s => z s s
  have match_on (t : ℝ) : EqOn y (z t) (Icc 0 (T t)) := by
    intro u hu
    have left : Icc 0 u ⊆ Icc 0 (T u) := Icc_subset_Icc_right (large u).le
    have right : Icc 0 u ⊆ Icc 0 (T t) := Icc_subset_Icc_right hu.2
    have agree : EqOn (z u) (z t) (Icc 0 u) :=
      unique_regular (F := field M)
        (fun s hs => (arc u).law s (left hs)) (fun s hs => (arc t).law s (right hs))
        (fun _ hs => field_regular M ((arc u).ordinary h (left hs)))
        (fun _ hs => field_regular M ((arc t).ordinary h (right hs)))
        ((arc u).start.trans (arc t).start.symm)
    exact agree (right_mem_Icc.mpr hu.1)
  refine ⟨y,(arc 0).start,fun t ht => ?_⟩
  have ht' : t ∈ Icc 0 (T t) := ⟨ht,(large t).le⟩
  refine ⟨(arc t).stays h ht',?_⟩
  refine ((arc t).law t ht').hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (large t))]
    with u hu hu'
  exact match_on t ⟨hu,hu'⟩

private def backwards (w : ℝ → State E) (t : ℝ) : State E :=
  ((w (-t)).1,-(w (-t)).2)

private lemma reverse_law {w : ℝ → State E} {t : ℝ}
    (h : HasDerivWithinAt w (field M (w (-t))) (Ici 0) (-t)) :
    HasDerivWithinAt (backwards w) (field M (backwards w t)) (Iic 0) t := by
  have neg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Iic 0) t :=
    (hasDerivAt_id' t).neg.hasDerivWithinAt
  have hw := h.scomp t neg (fun u hu => neg_nonneg.mpr hu)
  rw [neg_one_smul] at hw
  have v : HasDerivWithinAt (fun s => (w (-s)).2) (-(M.accel (w (-t)).1)) (Iic 0) t := hw.snd
  have q : HasDerivWithinAt (fun s => (w (-s)).1) (-(w (-t)).2) (Iic 0) t := hw.fst
  have k := v.neg
  rw [neg_neg] at k
  exact q.prodMk k

theorem Swift.whole (h : Swift M d P V) :
    ∃ z : ℝ → State E, z 0 = (P,V) ∧ ∀ t, d*(1+|t|) < gap (z t).1 ∧
      HasDerivAt z (field M (z t)) t := by
  obtain ⟨u,u₀,hu⟩ := h.future
  obtain ⟨w,w₀,hw⟩ := h.neg.future
  let z := fun t : ℝ => if 0 ≤ t then u t else backwards w t
  have a : EqOn z u (Ici 0) := fun _ ht => ite_eq_left ht
  have b : EqOn z (backwards w) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with e|e
    · subst t; simp only [z,le_refl,ite_true,u₀,backwards,neg_zero,w₀,neg_neg]
    exact ite_eq_right e.not_ge
  have pos (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt z (field M (z t)) (Ici 0) t := by
    rw [a (show t ∈ Ici 0 from ht)]
    exact (hu t ht).2.congr_of_mem (fun _ hu => a hu) ht
  have neg (t : ℝ) (ht : t ≤ 0) :
      HasDerivWithinAt z (field M (z t)) (Iic 0) t := by
    rw [b (show t ∈ Iic 0 from ht)]
    exact (reverse_law (t := t) (hw (-t) (neg_nonneg.mpr ht)).2).congr_of_mem (fun _ hu => b hu) ht
  refine ⟨z,(a self_mem_Ici).trans u₀,fun t => ⟨?_,?_⟩⟩
  · rcases le_total 0 t with e|e
    · rw [abs_of_nonneg e,a (show t ∈ Ici 0 from e)]
      exact (hu t e).1
    rw [abs_of_nonpos e,b (show t ∈ Iic 0 from e)]
    exact (hw (-t) (neg_nonneg.mpr e)).1
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (neg t ht.le).hasDerivAt (ge_mem_nhds ht)
  · subst t
    exact ((neg 0 le_rfl).union (pos 0 le_rfl)).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  exact (pos t ht.le).hasDerivAt (le_mem_nhds ht)

end ThreeBody.Space.Sides.Scatter
end
end
