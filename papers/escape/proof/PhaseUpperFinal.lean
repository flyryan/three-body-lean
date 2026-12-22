import PhaseUpperDrop

/-! At nonzero angular momentum a free velocity leaves exactly three independent position coordinates. -/
namespace Three.PhaseUpper
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


theorem at_most (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (l : ℓ≠0) (k : IsoStart.five S) :
    (positionEquations S).height≤3 := by
  obtain ⟨t,j,a⟩:=AxisRoom.patterns s p u n k
  have b:=AxisRoom.scales s p u n k a
  obtain ⟨r,i,o⟩:=n
  let w : Bool → V ℝ:=fun j=>Axial.axis t j r.1.pair
  have e : ∀ j,w j≠0:=fun j=>Axial.both o t j
  have pr := Tilt.pos_prime s p
  have v : (RingHom.ker (spanMap t w)).IsPrime:=RingHom.ker_isPrime _
  have z : positionEquations S < RingHom.ker (spanMap t w) := by
    refine lt_of_le_not_ge (fun f h=>span_iff.mpr (b f h r i)) ?_
    exact fun d=>l (stopped s u a.1 e (on_span e d) i)
  have h:=(Ideal.height_add_one_le_of_lt_of_isPrime z).trans (plane_height t e)
  exact (ENat.add_le_add_iff_right (show (1:ℕ∞)≠⊤ by simp)).mp (by
    rw [show (3:ℕ∞)+1=4 by norm_num];exact h)

theorem counts (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (l : ℓ≠0) (k : IsoStart.five S) :
    (cartEquations S).height=8 ∧ (positionEquations S).height=3 := by
  have e:=le_antisymm (at_most s p u n l k) (PhaseLower.rotating s p u n l k)
  exact ⟨by unfold IsoStart.five at k;rw [k,e];norm_num,e⟩

end
end Three.PhaseUpper
