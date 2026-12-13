module

public import ThreeBody.FlyFloor

/-! # A common lower bound for a compact prefix and an unbounded escaping tail -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

lemma Run.floor_near (H : Run z T) (ht : 0 < T)
    (hn : ∀ t ∈ Icc 0 T, near d (z t)) (hh : guarded d (z T))
    (hc : ∀ t ∈ Icc 0 T, 0 < length (z t)) (hd : 0 < d) :
    ∃ r > 0, ∀ᶠ q in 𝓝 (z 0), Constraints q → sheltered d r q := by
  have hcc := clearance_cont.comp_continuousOn H.cont
  obtain ⟨t,hi,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hcc
  have h₁ := clearance_pos (H.valid hi) (hc _ hi)
  have h₂ := margin_pos hh.2
  obtain ⟨r,hr,hm⟩ := exists_between (lt_min h₁ h₂)
  have hb := lt_min_iff.mp hm
  let P := fun p => segment d p ∧ r < clearance p
  have ho : ∀ p, P p → ∀ᶠ q in 𝓝 p, P q := fun _ hp =>
    (segment_open hp.1).and (clearance_cont.continuousAt.eventually (lt_mem_nhds hp.2))
  have hz : FlowPiece field P T z :=
    fun s hs => ⟨⟨⟨H.valid hs,hn _ hs⟩,hb.1.trans_le (hmin hs)⟩,H.deriv hs⟩
  have hq := (guarded_open hh).and ((margin_cont hh.1).eventually (lt_mem_nhds hb.2))
  refine ⟨r,hr,?_⟩
  filter_upwards [hz.tracked ht.le (fun _ h => field_regular _ h.1.1) ho _ hq] with q hu hq'
  obtain ⟨w,rfl,hw,he,hm'⟩ := hu
  exact safe_tail hd ht (z := w) (fun s hs => ⟨(hw s hs).1.1.1,(hw s hs).2⟩)
    (fun s hs => ⟨(hw s hs).1.1.2,(hw s hs).1.2⟩) he hm' hq'

theorem locked.shelter (H : locked d p) (hd : 0 < d) (Z : Future z)
    (hz : z 0 = p) (hc : ∀ t ≥ 0, 0 < length (z t)) :
    ∃ r > 0, ∀ᶠ q in 𝓝 p, Constraints q → sheltered d r q := by
  obtain ⟨T,hT,q,hr,hh⟩ := H
  obtain ⟨w,hw,rfl,K,hn⟩ := hr.path
  have he := FlowPiece.same K (Z.part T) field_regular (hw.trans hz.symm)
  rw [← hw]
  exact K.floor_near hT hn hh (fun t ht => by rw [he ht];exact hc _ ht.1) hd

lemma sheltered.lower (H : sheltered d r p) (hr : a ≤ r) : sheltered d a p := by
  obtain ⟨z,hz,h,hc⟩ := H
  exact ⟨z,hz,h,fun t ht => hr.trans (hc t ht)⟩

end ThreeBody.Release.Escape.Lift
