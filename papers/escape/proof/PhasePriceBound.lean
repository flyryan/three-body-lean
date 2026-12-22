import PhasePriceSign

/-! The two lost signs can only reduce the physical energy. No loss occurs at precisely the positive choices. -/
namespace Three.PhasePrice
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

lemma loss {C x : ℝ} (p : 0<C) (n : x≠0) :
    C/x≤C/|x| ∧ (C/x=C/|x| ↔ 0<x) := by
  rcases n.lt_or_gt with q|q
  · have k: C/x<C/|x|:=(div_neg_of_pos_of_neg p q).trans (div_pos p (abs_pos.mpr n))
    exact ⟨k.le,iff_of_false k.ne (not_lt.mpr q.le)⟩
  rw [abs_of_pos q]
  exact ⟨le_rfl,iff_of_true rfl q⟩

theorem bound (m : Data) (t : Edge) (h : ℝ) (n : A≠0) (q : R≠0) :
    actual m t h A R≤h ∧ (actual m t h A R=h ↔ 0<A ∧ 0<R) := by
  obtain ⟨a,i⟩:=loss (core_pos m t) n
  obtain ⟨b,k⟩:=loss (flank_pos m t) q
  unfold actual
  refine ⟨by linarith only [a,b],?_⟩
  rw [←i,←k]
  constructor
  · intro e
    constructor <;> linarith only [e,a,b]
  rintro ⟨x,y⟩
  linarith only [x,y]

theorem upper (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Valid r) (g : Oriented m t j ℓ r) (b : Lengths m h t j e r A R) :
    m.energy r.1 r.2≤h ∧ (m.energy r.1 r.2=h ↔ 0<A ∧ 0<R) := by
  rw [energy l w a g b]
  exact bound m t h b.1 b.2.1

end
end Three.PhasePrice
