import PhaseLowerCore

/-! Every family of positions aligned with the angular momentum has at least three independent constraints. -/
namespace Three.PhaseLower
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


def On (t : Edge) (j : Bool) (ℓ : V ℝ) (S : Set Snapshot) :=
  ∀ r∈S,Aligned t j ℓ r.1.pair

lemma condition (e : On t j ℓ S) :
    plane t j ℓ∈positionEquations S ∧
      ∀ i l,axisLin t j ℓ i l∈positionEquations S := by
  constructor
  · intro r h
    rw [measured,(e r h).2]
  intro i l r h
  rw [readLin,sub_eq_zero,mul_comm (ℓ l)]
  exact (Stretch.ratio (e r h).1 i l).symm

theorem at_least (p : (positionEquations S).IsPrime) (n : ℓ≠0)
    (e : On t j ℓ S) : 3≤(positionEquations S).height :=
  lower p n (condition e).1 (condition e).2

theorem rotating (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (l : ℓ≠0) (k : IsoStart.five S) :
    3≤(positionEquations S).height := by
  obtain ⟨t,i,a⟩:=AxisRoom.patterns s p u n k
  exact at_least (Tilt.pos_prime s p) l (t:=t) (j:=i) (fun _ h=>(a.2 _ h).2.1)

end
end Three.PhaseLower
