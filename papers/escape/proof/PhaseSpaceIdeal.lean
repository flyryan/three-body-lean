import PhaseSpaceMap

/-! Every polynomial on the three-parameter space is ruled by alignment alone. -/
namespace Three.PhaseSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


lemma bound (l : ℓ≠0) : 3≤(RingHom.ker (straight t j ℓ)).height := by
  refine PhaseLower.lower (t:=t) (j:=j) (RingHom.ker_isPrime _) l
    ((straight_iff l).mpr ?_) (fun i z=>(straight_iff l).mpr ?_)
  · intro q v
    rw [PhaseLower.measured,v.2]
  intro q v
  rw [readLin,sub_eq_zero,mul_comm (ℓ z)]
  exact (Stretch.ratio v.1 i z).symm

theorem exact_ideal (p : (positionEquations S).IsPrime) (l : ℓ≠0)
    (a : PhaseLower.On t j ℓ S) (d : (positionEquations S).height≤3) :
    positionEquations S=RingHom.ker (straight t j ℓ) := by
  have v : (RingHom.ker (straight t j ℓ)).IsPrime:=RingHom.ker_isPrime _
  have e : RingHom.ker (straight t j ℓ)≤positionEquations S :=
    fun _ h r i => (straight_iff l).mp h _ (a r i)
  rcases e.eq_or_lt with k|k
  · exact k.symm
  have i:=(Ideal.height_add_one_le_of_lt_of_isPrime k).trans d
  have z : (3:ℕ∞)+1≤3 := (add_le_add_left (bound (t:=t) (j:=j) l) _).trans i
  norm_num at z

lemma root (l : ℓ≠0) (a : PhaseLower.On t j ℓ S)
    (e : ∀ f∈positionEquations S, eval q f=0) : Aligned t j ℓ q := by
  obtain ⟨i,u⟩:=Function.ne_iff.mp l
  obtain ⟨h,y⟩:=PhaseLower.condition a
  have c:=e _ h
  rw [PhaseLower.measured] at c
  obtain ⟨b,v⟩:=ofRows (v:=Axial.axis t j q) (show ℓ i≠0 from u)
    (fun r=>by rw [←readLin];exact e _ (y i r))
  exact ⟨by rw [v,scaled_cross,cross_self,smul_zero],c⟩

end
end Three.PhaseSpace
