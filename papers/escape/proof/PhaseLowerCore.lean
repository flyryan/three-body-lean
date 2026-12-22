import PhaseLowerPlane

/-! The two equations cutting the fixed line survive removal of the perpendicular equation. -/
namespace Three.PhaseLower
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


lemma fixed (i l) :
    move t j ℓ (axisLin t j ℓ i l)=0 := by
  have d:=law t j ℓ
  have g (r) : move t j ℓ (C r)=0:=derivVec_C _ _
  have z : j≠(!j):=by cases j <;> decide
  have a (b) : move t j ℓ (Axial.axis t j X b)=0 := by
    have h:=slides (t:=t) (j:=j) (ℓ:=ℓ) j
    rw [otherSlide z] at h
    exact (congrFun h b).trans (map_zero C)
  rw [axisLin,d.sub,prodD d,prodD d,g,g,a,a]
  ring

theorem lower (p : P.IsPrime) (n : ℓ≠0) (u : plane t j ℓ∈P)
    (v : ∀ i l,axisLin t j ℓ i l∈P) : 3≤P.height := by
  have d:=law t j ℓ
  have k : move t j ℓ (plane t j ℓ)∉P:=by rw [varies];exact realOut C p (Umbilic.pos n).ne'
  have q:=core_prime C d p
  have y:=Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d u k)
  obtain ⟨Q,_,e,_⟩:=cutRow q ℓ n (t:=t) (j:=j) (fun i l=>core_fixed d (fixed i l) (v i l))
  have g : 2≤(core d P).height:=le_add_self.trans e
  rw [show (3:ℕ∞)=2+1 by norm_num]
  exact (add_le_add_left g _).trans y

end
end Three.PhaseLower
