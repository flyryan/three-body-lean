import PhaseUpperHeight

/-! If the static plane carries every state, angular momentum must vanish. -/
namespace Three.PhaseUpper
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


lemma on_span (n : ∀ j,w j≠0) (e : RingHom.ker (spanMap t w)≤positionEquations S) :
    pinned t w S := by
  intro r k j
  obtain ⟨i,g⟩:=Function.ne_iff.mp (n j)
  apply ofRows (show w j i≠0 from g)
  intro l
  rw [←readLin]
  refine e (span_iff.mpr ?_) r k
  intro a b
  obtain ⟨z,f⟩:=(show Along t w (spanOf t w a b) from spans.mpr ⟨a,b,rfl⟩) j
  rw [readLin,f,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

lemma stopped (s : S ⊆ m.shell h ℓ) (u : m.Persists S) (a : Match m t S)
    (n : ∀ j,w j≠0) (b : pinned t w S) (k : r∈S) : ℓ=0 := by
  have v : ∀ r∈S,m.Valid r:=fun _ i=>(s i).1
  have i:=b.speeds n v (invariant_set v u) k
  have e (j) : Axial.axis t j r.1.pair ×₃ Axial.axis t j r.2.pair=0 := by
    obtain ⟨_,h⟩:=b r k j
    obtain ⟨_,l⟩:=i j
    rw [h,l,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]
  have g:=SpinAxis.angular (s k) a.mass
  have d : B t r.1.pair ×₃ B t r.2.pair=0:=e false
  have f : Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0:=e true
  rw [d,f,smul_zero,smul_zero,zero_add] at g
  exact (smul_eq_zero.mp g).resolve_left (mul_ne_zero two_ne_zero m.mass_pos.ne')

end
end Three.PhaseUpper
