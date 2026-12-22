import PhaseMinimumSquare

/-! The minimum energy for the rotating base forces a unique radius at equality. -/
namespace Three.PhaseMinimum
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ} {J T r₀ : ℝ}


def threshold (m : Data) (t : Edge) (ℓ : V ℝ) :=
  floorEnergy (PhasePotential.sum m t) (toll m t true ℓ)

def size (m : Data) (t : Edge) (ℓ : V ℝ) :=
  optimal (PhasePotential.sum m t) (toll m t true ℓ)

lemma negative (m : Data) (t : Edge) (l : ℓ≠0) : threshold m t ℓ<0 :=
  floor_neg (sum_pos _ _) (toll_pos _ _ _ l)

lemma size_pos (m : Data) (t : Edge) (l : ℓ≠0) : 0<size m t ℓ :=
  opt_pos (sum_pos _ _) (toll_pos _ _ _ l)

lemma capacity_base (m : Data) (t : Edge) (P : Triple) (h : ℝ) :
    capacity m t true h P=(h+m.potential P)*(RealPhase.dist P.pair t)^2 := by
  rw [base_sq];rfl

lemma base_valid (k : Layout m t j ℓ e P) : B t P.pair≠0 :=
  Axial.base_ne (m:=m) (r:=(P,P)) ⟨k.1,k.2.1,k.2.1⟩ t

theorem estimate (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t true ℓ e P) (a : toll m t true ℓ≤capacity m t true h P) :
    threshold m t ℓ≤h ∧ (h=threshold m t ℓ →
      RealPhase.dist P.pair t=size m t ℓ ∧ Axial.H t P.pair=0 ∧
      toll m t true ℓ=capacity m t true h P) := by
  have b:=base_valid k
  have p:=base_pos b
  have v:=perp l k.2.2.1
  have g:=(bound w k.2.1 b v).2
  have n:=pow_pos p 2
  have i:=mul_le_mul_of_nonneg_right (add_le_add le_rfl g : h+_≤h+_) n.le
  rw [capacity_base] at a
  obtain ⟨f,z⟩:=least (sum_pos m t) (toll_pos m t true l) p (a.trans i)
  refine ⟨f,fun d=>?_⟩
  obtain ⟨x,y⟩:=z d
  have u:=le_antisymm i (y.symm.le.trans a)
  have o:=add_left_cancel (mul_right_cancel₀ n.ne' u)
  rw [capacity_base]
  exact ⟨x,(PhasePotential.maximum w k.2.1 b v).mp o,y.trans u.symm⟩

end
end Three.PhaseMinimum
