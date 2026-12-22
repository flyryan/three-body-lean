import PhaseMinimumFinal

/-! Build any positive base radius in a plane with a prescribed normal. -/
namespace Three.PhaseOrbitBase
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


lemma unit_perp (ℓ : V ℝ) : ∃ v : V ℝ, v ⋆₃ v=1 ∧ ℓ ⋆₃ v=0 := by
  obtain ⟨d,n,f⟩:=Data.perpendicular ℓ
  have k:=(length_pos_iff d).mpr n
  have y:len d*len d=d ⋆₃ d:=Real.mul_self_sqrt (RealPhase.sq_nonneg _)
  refine ⟨(len d)⁻¹ • d,?_,by rw [dot_mul,dot_comm,f,mul_zero]⟩
  rw [mul_dot,dot_mul,←y,inv_mul_cancel_left₀ k,inv_mul_cancel₀ k]

lemma distance (u : x ⋆₃ x=1) (a : 0<c) (v : B t q=c • x) :
    RealPhase.dist q t=c := by
  apply (sq_eq_sq₀ (d_nn q t) a.le).mp
  rw [base_sq,v,mul_dot,dot_mul,u];ring

def make (m : Data) (t : Edge) (x y : V ℝ) := m.body (arrange t x y)

lemma made (m : Data) (t : Edge) (x y : V ℝ) :
    B t (make m t x y).pair=x ∧ Axial.H t (make m t x y).pair=y := by
  rw [make,body_pair]
  exact base_alt t x y

lemma regular (m : Data) (t : Edge) (n : x≠0) (o : x ⋆₃ y=0) :
    (make m t x y).apart := by
  obtain ⟨c,f⟩:=made m t x y
  exact (Triple.admissible _).mp
    (PhasePotential.apart (c.trans_ne n) (by rw [c,f,o]))

theorem design (m : Data) (t : Edge) (ℓ e : V ℝ) (a : 0<c) :
    ∃ P, Layout m t true ℓ e P ∧ RealPhase.dist P.pair t=c ∧ Axial.H t P.pair=0 := by
  obtain ⟨x,u,d⟩:=unit_perp ℓ
  obtain ⟨g,k⟩:=made m t (c • x) 0
  refine ⟨make m t (c • x) 0,⟨regular m t (smul_ne_zero a.ne' (SpinTurn.unit_ne u))
    (dot_zero _),m.body_centered _,⟨?_,?_⟩,by simp⟩,distance u a g,k⟩
  · change Axial.H t _ ×₃ ℓ=0
    rw [k,zero_cross]
  change ℓ ⋆₃ B t _=0
  rw [g,dot_mul,d,mul_zero]

end
end Three.PhaseOrbitBase
