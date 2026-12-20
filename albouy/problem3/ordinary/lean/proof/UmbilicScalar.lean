import UmbilicTangent

/-! The shape operator is scalar. Constancy of the scalar follows
by applying the commutator identity to the unit normal itself. -/
namespace Three.Umbilic.Sheet
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {D T F Z : E → E}
  {x v w n : V E} {b : E} (s : Sheet c F Z x v w n)
include s

lemma constant (h : ∀ D, Delta c D → D ∘ n=b • (D ∘ x)) : Rigid c b := by
  have p {D T} (d : Delta c D) (t : Delta c T) :
      (D b) • (T ∘ x)=(T b) • (D ∘ x) := by
    have z := h _ (d.br t)
    rw [br_vec,h _ t,h _ d,dif_smul d.law,dif_smul t.law,br_vec,smul_sub] at z
    rw [add_sub_add_comm] at z
    exact sub_eq_zero.mp (add_right_cancel (z.trans (zero_add _).symm))
  have a := congrArg (v ⋆₃ ·) (p s.time (s.move.br s.time))
  rw [s.side,s.speed,dot_mul,dot_mul,s.orth,mul_zero] at a
  have r := (mul_eq_zero.mp a.symm).resolve_right s.nv
  intro D d
  have i := congrArg (w ⋆₃ ·) (p d (s.move.br s.time))
  rw [s.side,r,zero_smul,dot_zero,dot_mul] at i
  exact (mul_eq_zero.mp i).resolve_right s.nw

variable [CharZero E] (k : Z (n ⋆₃ (F ∘ v))=0)
include k

lemma first : ∃ b : E, F ∘ n=b • v ∧ Z b=0 := by
  let b := ((F ∘ n) ⋆₃ v)/(v ⋆₃ v)
  have u : ((F ∘ n) ⋆₃ v)=b*(v ⋆₃ v) := (div_mul_cancel₀ _ s.nv).symm
  refine ⟨b,sub_eq_zero.mp (perp_zero s.frame ?_ ?_ ?_),?_⟩
  · rw [dot_sub,dot_mul,dot_comm v (F ∘ n),u,sub_self]
  · rw [dot_sub,dot_mul,dot_comm w (F ∘ n),s.diagonal k,dot_comm w v,s.orth,mul_zero,sub_zero]
  · rw [dot_sub,dot_mul,s.normal_deriv s.time.law,s.normal,mul_zero,sub_zero]
  apply killDiv s.move.law
  · rw [s.curvature,s.move.law.neg,k,neg_zero]
  rw [dif_sq s.move.law,s.change,s.orth,mul_zero]

theorem scalar : ∃ b : E, Rigid c b ∧ ∀ D, Delta c D → D ∘ n=b • (D ∘ x) := by
  obtain ⟨b,a,z⟩ := s.first k
  have t : bracket Z F ∘ n=b • w := by
    rw [fix_br s.time.law s.steady,a,dif_const_smul s.move.law z,s.change]
  have g (D) (d : Delta c D) : D ∘ n=b • (D ∘ x) := by
    apply sub_eq_zero.mp
    apply perp_zero s.frame
    · rw [dot_sub,dot_comm v (D ∘ n),s.pair_v d,a,mul_dot,dot_mul,sub_self]
    · rw [dot_sub,dot_comm w (D ∘ n),s.pair_w d,t,mul_dot,dot_mul,sub_self]
    rw [dot_sub,s.normal_deriv d.law,dot_mul,s.tangent _ d,mul_zero,sub_zero]
  exact ⟨b,s.constant g,g⟩

#print axioms scalar
end
end Three.Umbilic.Sheet
