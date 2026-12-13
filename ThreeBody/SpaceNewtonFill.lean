module

public import ThreeBody.SpaceNewtonForces

/-! # Testing for continuation without assuming the target lies in the lifetime -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

/-- This auxiliary extension only serves to detect a finite endpoint.
A validated positive separation excludes all points outside the lifetime. -/
def filled (M : Masses) (Q V : Triple3) (D : Set ℝ) (F : ℝ → Triple3) : ℝ → Triple3 := by
  classical
  exact D.piecewise F (fun t => diag (M.center Q + t • M.center V))

lemma inside (H : MaximalFlight M Q V D F) (ht : t ∈ D) :
    F =ᶠ[𝓝 t] filled M Q V D F := by
  classical
  filter_upwards [H.flight.isOpen.mem_nhds ht] with x hx
  simp [filled,hx]

lemma inside_of_apart (ha : Sundman.ordinary (filled M Q V D F t)) : t ∈ D := by
  classical
  by_contra h
  simp [filled,h,ordinary_edges,diag] at ha

lemma end_limit (H : MaximalFlight M Q V D F) (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto F (𝓝[D] t) (𝓝 (diag (M.center Q + t • M.center V))) := by
  have hi := H.flight.interval.ordConnected
  have hz := H.flight.origin
  have hn : D.Nonempty := ⟨0,hz⟩
  rcases le_total (0:ℝ) t with hp|hp
  · have hl : D ⊆ Iio t := fun a ha =>
      show a < t from lt_of_not_ge fun h => ho (hi.out hz ha ⟨hp,h⟩)
    have hb : BddAbove D := ⟨t,fun a ha => (hl ha).le⟩
    have he : sSup D = t := le_antisymm (csSup_le hn (fun a ha => (hl ha).le))
      ((closure_minimal (show D ⊆ Iic (sSup D) from fun _ => le_csSup hb) isClosed_Iic) ht)
    have h := H.ends.1 hb
    rw [he] at h
    exact h.mono_left (nhdsWithin_mono t hl)
  have hl : D ⊆ Ioi t := fun a ha =>
    show t < a from lt_of_not_ge fun h => ho (hi.out ha hz ⟨h,hp⟩)
  have hb : BddBelow D := ⟨t,fun a ha => (hl ha).le⟩
  have he : sInf D = t := le_antisymm
    ((closure_minimal (show D ⊆ Ici (sInf D) from fun _ => csInf_le hb) isClosed_Ici) ht)
    (le_csInf hn (fun a ha => (hl ha).le))
  have h := H.ends.2 hb
  rw [he] at h
  exact h.mono_left (nhdsWithin_mono t hl)

theorem fill_continuous (H : MaximalFlight M Q V D F) : Continuous (filled M Q V D F) := by
  classical
  let w := fun t : ℝ => diag (M.center Q + t • M.center V)
  have hw : Continuous w := by unfold w diag; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t ∈ D
  · exact (H.flight.laws t ht).cont.congr (inside H ht)
  change Tendsto (D.piecewise F w) (𝓝 t) (𝓝 (D.piecewise F w t))
  rw [piecewise_eq_of_notMem _ _ _ ht]
  apply Filter.Tendsto.piecewise _ (hw.continuousAt.tendsto.mono_left inf_le_left)
  change Tendsto F (𝓝[D] t) (𝓝 (w t))
  by_cases hc : t ∈ _root_.closure D
  · exact end_limit H hc ht
  rw [mem_closure_iff_nhdsWithin_neBot,not_neBot] at hc
  rw [hc]
  exact tendsto_bot

/-- On a separated segment the usual physical equations alone are used. -/
structure Dynamics (M : Masses) (F : ℝ → Triple3) : Prop where
  cont : Continuous F
  laws : ∀ t, Sundman.ordinary (F t) →
    HasDerivAt F (deriv F t) t ∧ HasDerivAt (deriv F) (M.accel (F t)) t

theorem dynamics (H : MaximalFlight M Q V D F) : Dynamics M (filled M Q V D F) := by
  refine ⟨fill_continuous H,fun t ht => ?_⟩
  have ha := inside_of_apart ht
  have he := inside H ha
  rw [←he.eq_of_nhds] at ht
  obtain ⟨_,h₁,h₂⟩ := (H.flight.laws _ ha).regular ht
  constructor
  · rw [←he.deriv_eq]
    exact h₁.hasDerivAt.congr_of_eventuallyEq he.symm
  rw [←he.eq_of_nhds]
  exact h₂.congr_of_eventuallyEq he.deriv.symm

end Newton

end ThreeBody.Space
