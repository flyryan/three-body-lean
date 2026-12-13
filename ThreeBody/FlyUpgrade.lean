module

public import ThreeBody.FlyAccess

/-! # Making the escape safe while preserving arbitrary open restrictions at the start -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

variable {P : Phase → Prop}

lemma Route.upgrade (hr : Route d T p (z 0)) (hT : 0 < T)
    (hd : 0 < d) (Z : Future z) (ha : Anchor d (z 0)) (hf : Constraints (z 0))
    (hB : 1 ≤ B) (he : |energy (z 0)| < B) (hv : ‖speed (z 0)‖ < B)
    (hl : -B ≤ innerEnergy (z 0)) (hu : B * length (z 0) ≤ 1/8)
    (hy : runway B + 20 ≤ height (z 0)) (hj : ∀ t ≥ 0, ¬ secure (z t))
    (hp : ∀ᶠ a in 𝓝 p, P a) :
    ∃ a, P a ∧ Constraints a ∧ locked d a := by
  have hs : Continuous speed := by unfold speed; fun_prop
  have hq := (hr.backward hp).and (ha.open_at.and
    (((energy_cont ha.valid).abs.eventually (gt_mem_nhds he)).and
    (hs.norm.continuousAt.eventually (gt_mem_nhds hv))))
  have G := ha.leaves hf.defect_one
  have hn := ((Z.part 0).bound_pair G (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)).1
  have hm : 1 ≤ ‖outer (z 0)‖ := (le_trans (by norm_num) G.above).trans (height_le _)
  obtain ⟨δ,hδ,q,⟨⟨a,haq,hp'⟩,hb,he',hv'⟩,N⟩ :=
    change_inside hB hf hl (hn.le.trans (by norm_num)) hu hm hq
  have hqf := N.constraint
  have G' := hb.leaves hqf.defect_one
  obtain ⟨w,hw,W⟩ := G'.extends_forever
  subst q
  have hY : height (w 0) = height (z 0) := congrArg Complex.im N.outer_eq
  have h₁ : LaunchBound B (z 0) := ⟨G,he.le,hv.le,hy⟩
  have h₂ : LaunchBound B (w 0) := ⟨G',he'.le,hv'.le,hy.trans_eq hY.symm⟩
  obtain ⟨t,ht,hs'⟩ := ((eventually_ge_atTop 0).and
    (retained_eventually hB hδ Z W h₁ h₂ N hj)).exists
  exact ⟨a,hp',haq.constraints.mpr hqf,haq.finish hT W hd hb hqf ht hs'⟩

theorem access.improve (H : access d p) (hd : 0 < d) (hf : Constraints p)
    (hp : ∀ᶠ a in 𝓝 p, P a) :
    ∃ a, P a ∧ Constraints a ∧ locked d a := by
  by_cases h : locked d p
  · exact ⟨p,hp.self_of_nhds,hf,h⟩
  obtain ⟨T,hT,q,hr,ha⟩ := H
  have hc := hr.constraints.mp hf
  have G := ha.leaves hc.defect_one
  obtain ⟨z,hz,Z⟩ := G.extends_forever
  subst q
  have hj := hr.advance hT Z hd ha hc h
  let B := budget (z 0)
  have hB : 1 ≤ B := budget_one _
  obtain ⟨s,hs,hy,hu⟩ := Z.visits G hB hj (runway B + 20)
  have h₀ := (Z.part s).budget_bounds G (right_mem_Icc.mpr hs)
  obtain ⟨hu',ha'⟩ := Z.routes hd ha hc hs
  let w t := z (s+t)
  have hw : w 0 = z s := by unfold w;rw [add_zero]
  have W : Future w := Z.rest hs
  have hw' : Route d (T+s) p (w 0) := hw.symm ▸ hr.trans hu'
  apply hw'.upgrade (add_pos_of_pos_of_nonneg hT hs) hd W _ (hw'.constraints.mp hf) hB
    _ _ _ _ _ _ hp
  · rw [hw]; exact ha'
  · rw [hw]; exact h₀.1
  · rw [hw]; exact h₀.2.1
  · rw [hw]; exact h₀.2.2
  · rw [hw]; exact hu
  · rw [hw]; exact hy
  exact fun t ht => hj _ (add_nonneg hs ht)

end ThreeBody.Release.Escape.Lift
