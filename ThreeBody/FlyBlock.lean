module

public import ThreeBody.FlySafe

/-! # Both tails and the finite flyby share one separation bound near a single start -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

lemma access.future (H : access d p) (hf : Constraints p) :
    ∃ z, z 0 = p ∧ Future z := by
  obtain ⟨T,hT,q,hr,ha⟩ := H
  obtain ⟨z,rfl,rfl,G,_⟩ := hr.path
  have hg := ha.leaves (hr.constraints.mp hf).defect_one
  obtain ⟨w,hw,W⟩ := hg.extends_forever
  refine ⟨splice z w T,before _ _ hT.le,fun t ht => ?_⟩
  exact FlowPiece.link (r := t) G (W.part (t-T)) hw t (right_mem_Icc.mpr ht)

lemma shelter_both (hd : 0 < d) (hf : Constraints p) (he : project p ∈ avoided)
    (hx : locked d p) (hy : locked d (mirror p)) :
    ∃ r > 0, ∀ᶠ q in 𝓝 p, Constraints q → sheltered d r q ∧ sheltered d r (mirror q) := by
  obtain ⟨z,rfl,Z⟩ := hx.weaker.future hf
  obtain ⟨w,hw,W⟩ := hy.weaker.future hf.mirror
  have C := join_complete Z W hw
  have h₀ := joined_right hw (le_refl 0)
  have hs := C.safe (by rw [h₀]; exact hf.defect_one) (by rw [h₀];exact hf.spin_zero)
    (by rw [h₀];exact he)
  obtain ⟨a,ha,h₁⟩ := hx.shelter hd Z rfl (fun t ht => by rw [← joined_right hw ht];exact hs _)
  obtain ⟨b,hb,h₂⟩ := hy.shelter hd W hw (fun t ht => by
    have hh := hs (-t)
    rw [joined_left _ _ (neg_nonpos.mpr ht),neg_neg] at hh
    exact hh)
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [h₁,mirrored h₂] with q hq hh h
  exact ⟨(hq h).lower (min_le_left _ _),(hh h.mirror).lower (min_le_right _ _)⟩

lemma sheltered.voyage (H : sheltered d r p) (K : sheltered d r (mirror p))
    (hr : 0 < r) (hf : Constraints p) (ha : Ready d 1 p) :
    ∃ z, z 0 = p ∧ Voyage d z ∧ ∀ t, r ≤ clearance (z t) := by
  obtain ⟨z,rfl,Z,hz⟩ := H
  obtain ⟨w,hw,W,hv⟩ := K
  have C := join_complete Z.future W.future hw
  have h₀ := joined_right hw (le_refl 0)
  have hh (t : ℝ) : r ≤ clearance (joined z w t) := by
    rcases le_total t 0 with ht|ht
    · rw [joined_left _ _ ht,clearance_mirror]
      exact hv _ (neg_nonneg.mpr ht)
    rw [joined_right hw ht]
    exact hz _ ht
  refine ⟨_,h₀,⟨C,by rw [h₀];exact hf.defect_one,by rw [h₀];exact hf.spin_zero,
    fun t => hr.trans_le ((hh t).trans (min_le_left _ _)),⟨1,by rw [h₀];exact ha⟩,
    Z.congr (fun _ ht => joined_right hw ht) (fun _ _ => C _),W.congr ?_ C.past⟩,hh⟩
  intro t ht
  rw [joined_left z w (neg_nonpos.mpr ht),mirror_mirror,neg_neg]

theorem open_voyages (hd : 0 < d) :
    ∃ (p : Phase) (r : ℝ), 0 < r ∧ 0 < (root p).re ∧ Constraints p ∧ energy p < 0 ∧
      ∀ᶠ q in 𝓝 p, Constraints q → ∃ z, z 0 = q ∧ Voyage d z ∧ ∀ t, r ≤ clearance (z t) := by
  obtain ⟨p,hf,he,h₀,hx,hy⟩ := protected_start hd
  obtain ⟨r,hr,hh⟩ := shelter_both hd hf he hx hy
  have hp := h₀.self_of_nhds
  refine ⟨p,r,hr,hp.1,hf,hp.2.energy_lt.trans (by norm_num),?_⟩
  filter_upwards [hh,h₀] with q hq hq' h
  exact (hq h).1.voyage (hq h).2 hr h hq'.2

end ThreeBody.Release.Escape.Lift
