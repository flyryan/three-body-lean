import GramArc

/-! Polynomial relations on the three physical distances, the three
squares or the two-position Gram table are interchangeable. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open MvPolynomial Symmetry Restriction Family.Pos

def lengths (S : Set Snapshot) :=
  ∃ f : SidePoly, f≠0 ∧ ∀ r∈S, eval (dist r.1.pair) f=0

def pos : Gram.Coordinates R where
  c := C
  C := cols
  x := Xd
  y := Yd
  hx := by simp [cols]
  hy := by simp [cols]
  determines := by
    intro _ _ _ _ d h t
    exact determines d h t

lemma square_in (e) : RealPhase.square e∈squared.range := ⟨X e,eval₂Hom_X' _ _ _⟩
lemma square_scalar (t : ℝ) : (C t : R)∈squared.range := ⟨C t,eval₂Hom_C _ _ _⟩
lemma mixed_in : Xd ⋆₃ Yd∈squared.range := by
  have x : Xd ⋆₃ Xd∈squared.range := square_in .x
  have y : Yd ⋆₃ Yd∈squared.range := square_in .y
  have z : (Xd+Yd) ⋆₃ (Xd+Yd)∈squared.range := square_in .z
  have t := squared.range.mul_mem (square_scalar 2⁻¹)
    (squared.range.sub_mem (squared.range.sub_mem z x) y)
  have e : (C (2:ℝ)⁻¹:R) * (((Xd+Yd) ⋆₃ (Xd+Yd) - Xd ⋆₃ Xd) - Yd ⋆₃ Yd)=Xd ⋆₃ Yd := by
    rw [add_dot,dot_add,dot_add,dot_comm Yd Xd]
    have a : (C (2:ℝ)⁻¹:R) * 2=1 := by
      rw [←map_ofNat (C : ℝ →+* R) 2,←map_mul,inv_mul_cancel₀ two_ne_zero,map_one]
    linear_combination (Xd ⋆₃ Yd) * a
  rwa [e] at t

lemma position_pairs : pos.Pairs squared.range := by
  refine ⟨square_scalar,?_⟩
  intro x i y j
  simp only [pos,cols,Set.mem_insert_iff,Set.mem_singleton_iff] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact square_in .x
  · exact mixed_in
  · rw [dot_comm];exact mixed_in
  exact square_in .y

lemma criterion_lengths {S : Set Snapshot} :
    lengths S ↔ ¬Agrees squared.range (positionEquations S) ⊥ := by
  constructor
  · rintro ⟨f,n,k⟩ a
    let J : Ideal SidePoly := ⨅ r∈S, RingHom.ker (eval (dist r.1.pair))
    have j : f∈J := by
      simp only [J,Ideal.mem_iInf,RingHom.mem_ker]
      exact k
    obtain ⟨g,w,v⟩ := compress j n
    have t : squared g∈positionEquations S := by
      intro r u
      rw [eval_squares]
      exact (show J ≤ RingHom.ker (eval (dist r.1.pair)) from iInf₂_le r u) w
    have z := Ideal.mem_bot.mp (a _ ⟨g,rfl⟩ t)
    apply v
    apply side_injective
    apply MvPolynomial.C_injective (σ:=Idx)
    rw [map_zero,←side_eq,←squared_eq,z,map_zero]
  intro h
  by_contra bad
  apply h
  rintro _ ⟨g,rfl⟩ u
  rw [Ideal.mem_bot]
  have w : doubled g=0 := by
    by_contra y
    exact bad ⟨doubled g,y,fun r k => by rw [←eval_squares];exact u _ k⟩
  have j : embedQ (squared g)=0 := by rw [squared_eq,w,map_zero]
  exact pos_inj (congrArg Subtype.val (show RealPhase.pos (squared g)=RealPhase.pos 0 from
    MvPolynomial.C_injective _ _ (show embedQ (squared g)=embedQ 0 by rwa [map_zero])))

end
end Three.RealPhase.Data.Shape
