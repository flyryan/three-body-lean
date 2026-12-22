import PhasePriceBound

/-! The kinetic floor in the signed variables follows from the actual angular equation. -/
namespace Three.PhasePrice
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

def rho (j : Bool) (A R : ℝ) :=
  if j then A^2 else R^2-A^2

def Pay (j : Bool) (c d J h A R : ℝ) : Prop :=
  A≠0 ∧ R≠0 ∧ A^2≤R^2 ∧ 0<rho j A R ∧ J/rho j A R≤h+c/A+d/R

lemma squared (j : Bool) (t : Edge) (P : Triple) (a : B t P.pair ⋆₃ B t P.pair=A^2)
    (z : B t P.pair ⋆₃ B t P.pair + Axial.H t P.pair ⋆₃ Axial.H t P.pair=R^2) :
    radius t j P ⋆₃ radius t j P=rho j A R := by
  cases j
  · change Axial.H t P.pair ⋆₃ Axial.H t P.pair=R^2-A^2
    linarith only [a,z]
  exact a

theorem pay (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Valid r) (g : Oriented m t j ℓ r) (b : Lengths m h t j e r A R) :
    Pay j (core m t) (flank m t) (toll m t j ℓ) h A R := by
  have i:=member l w a g rfl
  have f:=(PhaseBarrier.positions (j:=j) (e:=Place.bearing t r.1.pair)
    (P:=r.1) (h:=m.energy r.1 r.2) l w).mp ⟨r.2,i⟩
  have y:=squared j t r.1 b.2.2.1 b.2.2.2.1
  have n:=Umbilic.pos (PhaseBarrier.nonzero l f.2)
  have u:=f.2
  rw [capacity,Data.energy,sub_add_cancel] at u
  have k:=b.2.2.2.2.2
  rw [speed_eq w j a.2.2] at k
  refine ⟨b.1,b.2.1,?_,y ▸ n,?_⟩
  · rw [←b.2.2.1,←b.2.2.2.1]
    exact le_add_of_nonneg_right (RealPhase.sq_nonneg _)
  have e:h+core m t/A+flank m t/R=m.kinetic r.2:=by linarith only [k]
  rw [←y,div_le_iff₀ n,e]
  exact u

end
end Three.PhasePrice
