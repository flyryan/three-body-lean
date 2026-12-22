import PhaseSpaceIdeal

/-! All polynomial consequences on positions for a rotating family with one free velocity. -/
namespace Three.PhaseSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


def Exact (t : Edge) (j : Bool) (ℓ : V ℝ) (S : Set Snapshot) :=
  (∀ f : R, f∈positionEquations S ↔ ∀ q,Aligned t j ℓ q → eval q f=0) ∧
  ∀ q, (∀ f∈positionEquations S,eval q f=0) ↔ Aligned t j ℓ q

theorem complete (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (l : ℓ≠0) (k : IsoStart.five S)
    (a : PhaseLower.On t j ℓ S) : Exact t j ℓ S := by
  have e:=exact_ideal (Tilt.pos_prime s p) l a (PhaseUpper.at_most s p u n l k)
  have h (f : R) : f∈positionEquations S ↔ ∀ q,Aligned t j ℓ q → eval q f=0 := by
    rw [e,straight_iff l]
  exact ⟨h,fun _=>⟨root l a,fun y f v=>(h f).mp v _ y⟩⟩

theorem describe (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (l : ℓ≠0) (k : IsoStart.five S) :
    ∃ t j, Pattern m t j ℓ S ∧ Exact t j ℓ S := by
  obtain ⟨t,j,a⟩:=AxisRoom.patterns s p u n k
  exact ⟨t,j,a,complete s p u n l k (fun _ i=>(a.2 _ i).2.1)⟩

end
end Three.PhaseSpace
