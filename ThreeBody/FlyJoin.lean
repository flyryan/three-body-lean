module

public import ThreeBody.FlyZone

/-! # Choosing collision-free data in the two-sided window -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p : Phase} {R : ℝ}

theorem Ready.depart (H : Ready d R p) (hd : 0 < d) (hr : 10000 ≤ R)
    (hm : 200 < d*R) (hf : defect p = 1) :
    (∃ z, z 0 = p ∧ Sails d z) ∧ (∃ w, w 0 = mirror p ∧ Sails d w) :=
  ⟨embark hd hr hm H.outward H.energy_lt hf,
    embark hd hr hm H.inward ((mirror_energy p).trans_lt H.energy_lt)
      ((mirror_defect p).trans hf)⟩

structure Voyage (d : ℝ) (z : ℝ → Phase) : Prop where
  complete : Complete z
  lifted : defect (z 0) = 1
  balanced : spin (z 0) = 0
  safe : ∀ t, 0 < length (z t)
  ready : ∃ R, Ready d R (z 0)
  front : Sails d z
  back : Sails d (fun t => mirror (z (-t)))

lemma Sails.congr (H : Sails d z) (he : ∀ t ≥ 0, w t = z t)
    (hw : Future w) : Sails d w := by
  refine ⟨hw,fun t ht => by rw [he t ht]; exact H.chamber t ht,?_⟩
  obtain ⟨S,hs,hh⟩ := H.leave
  exact ⟨S,hs,by rw [he S hs.le]; exact hh⟩

lemma Complete.past {x : ℝ → Phase} (H : Complete x) :
    Future (fun t => mirror (x (-t))) := by
  intro t _
  refine ⟨mirror_valid (H.valid _),?_⟩
  have hh := (mirror_deriv (H.deriv (-t))).scomp t (hasDerivAt_id' t).neg
  rw [mirror_field]
  simpa only [Function.comp_def,Pi.neg_apply,neg_one_smul] using hh

theorem select (hd : 0 < d) (hr : 10000 ≤ R) (hm : 200 < d*R)
    (hp : Ready d R p) (hf : defect p = 1) (hs : spin p = 0)
    (ha : project p ∈ avoided) : ∃ z, z 0 = p ∧ Voyage d z := by
  obtain ⟨⟨z,hz,Z⟩,⟨w,hw,W⟩⟩ := hp.depart hd hr hm hf
  have hwz : w 0 = mirror (z 0) := by rw [hz,hw]
  have hj := join_complete Z.future W.future hwz
  have h₀ := (joined_right hwz (le_refl 0)).trans hz
  have h₁ := (congrArg defect h₀).trans hf
  have h₂ := (congrArg spin h₀).trans hs
  refine ⟨_,h₀,hj,h₁,h₂,hj.safe h₁ h₂ (by rw [h₀];exact ha),
    ⟨R,by rw [h₀];exact hp⟩,
    Z.congr (fun _ ht => joined_right hwz ht) (fun _ _ => hj _),W.congr ?_ hj.past⟩
  intro t ht
  rw [joined_left z w (neg_nonpos.mpr ht),mirror_mirror,neg_neg]

theorem voyages (hd : 0 < d) : ∃ z, Voyage d z := by
  let R := 10001 + 201/d
  have hr : 10000 ≤ R := by unfold R; linarith only [show 0 < 201/d by positivity]
  have hm : 200 < d*R := by
    unfold R
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    linarith
  obtain ⟨c,hc⟩ := open_launch hd (lt_of_lt_of_le (by norm_num) hr)
  obtain ⟨q,hq,h₁,h₂⟩ := dense_avoidance.inter_nhds_nonempty hc
  obtain ⟨z,_,H⟩ := select hd hr hm h₂ (initial_defect h₁) (initial_spin h₁)
    (by rw [project_initial];exact hq)
  exact ⟨z,H⟩

end ThreeBody.Release.Escape.Lift
