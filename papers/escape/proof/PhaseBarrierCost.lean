import PhaseBarrierEllipse

/-! The cleared inequality includes the obstruction at a zero rotating radius. -/
namespace Three.PhaseBarrier
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


def capacity (m : Data) (t : Edge) (j : Bool) (h : ℝ) (P : Triple) :=
  (h+m.potential P)*(radius t j P ⋆₃ radius t j P)

lemma nonzero (l : ℓ≠0) (d : toll m t j ℓ≤capacity m t j h P) :
    radius t j P≠0 := by
  intro e
  rw [capacity,e,zero_dot,mul_zero] at d
  exact (toll_pos m t j l).not_ge d

lemma fits (n : radius t j P≠0) :
    0≤room m t j ℓ h P ↔ toll m t j ℓ≤capacity m t j h P := by
  rw [room,capacity,mul_nonneg_iff_of_pos_left zero_lt_two,sub_nonneg,
    div_le_iff₀ (Umbilic.pos n)]

lemma interior (n : radius t j P≠0) :
    0<room m t j ℓ h P ↔ toll m t j ℓ<capacity m t j h P := by
  rw [room,capacity,mul_pos_iff_of_pos_left zero_lt_two,sub_pos,
    div_lt_iff₀ (Umbilic.pos n)]

theorem positions (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (∃ U, (P,U)∈SpinRates.states m h ℓ t j e) ↔
      Layout m t j ℓ e P ∧ toll m t j ℓ≤capacity m t j h P := by
  constructor
  · rintro ⟨U,i⟩
    obtain ⟨k,n,a,b,_,g⟩:=(characterize l w).mp i
    exact ⟨k,(fits n).mp (g ▸ nonneg m t j l n a b)⟩
  rintro ⟨k,d⟩
  have n:=nonzero l d
  obtain ⟨a,f,_⟩:=solve m t j l n ((fits n).mpr d) 0
  exact ⟨_,launch l w k n f⟩

end
end Three.PhaseBarrier
