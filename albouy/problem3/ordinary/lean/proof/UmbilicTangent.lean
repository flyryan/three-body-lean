import UmbilicLaw

/-! A time direction and a vertical variation provide a tangent frame.
The normal is fixed by every vertical derivation. No smooth chart or
choice of local branch of the velocity fibre is assumed. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E} {x v w n : V E}

structure Sheet (c : ℝ →+* E) (F Z : E → E) (x v w n : V E) : Prop where
  time : Delta c F
  move : Delta c Z
  speed : F ∘ x=v
  vert : Z ∘ x=0
  change : Z ∘ v=w
  orth : v ⋆₃ w=0
  nv : v ⋆₃ v≠0
  nw : w ⋆₃ w≠0
  unit : n ⋆₃ n=1
  frame : (v ×₃ w) ⋆₃ n≠0
  tangent : ∀ D, Delta c D → n ⋆₃ (D ∘ x)=0

namespace Sheet
variable (s : Sheet c F Z x v w n)
include s

lemma side : bracket Z F ∘ x=w := by
  rw [fix_br s.time.law s.vert,s.speed,s.change]
lemma normal : n ⋆₃ v=0 := by rw [←s.speed];exact s.tangent _ s.time
lemma normal' : n ⋆₃ w=0 := by rw [←s.side];exact s.tangent _ (s.move.br s.time)

lemma pair_v (d : Delta c D) : (D ∘ n) ⋆₃ v=(F ∘ n) ⋆₃ (D ∘ x) := by
  rw [←s.speed,paired s.tangent d s.time]
lemma pair_w (d : Delta c D) : (D ∘ n) ⋆₃ w=(bracket Z F ∘ n) ⋆₃ (D ∘ x) := by
  rw [←s.side,paired s.tangent d (s.move.br s.time)]

variable [CharZero E]
lemma normal_deriv (d : Law D) : n ⋆₃ (D ∘ n)=0 := by
  have z := congrArg D s.unit
  rw [dif_sq d,d.one] at z
  exact (mul_eq_zero.mp z).resolve_left two_ne_zero

lemma steady : Z ∘ n=0 := by
  refine perp_zero s.frame ?_ ?_ (s.normal_deriv s.move.law)
  · rw [dot_comm,s.pair_v s.move,s.vert,dot_zero]
  rw [dot_comm,s.pair_w s.move,s.vert,dot_zero]

omit [CharZero E] in
lemma curvature : (F ∘ n) ⋆₃ v= -(n ⋆₃ (F ∘ v)) := by
  have h := congrArg F s.normal
  rw [dif_dot s.time.law,s.time.law.zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma diagonal (k : Z (n ⋆₃ (F ∘ v))=0) : (F ∘ n) ⋆₃ w=0 := by
  have h := congrArg Z s.curvature
  have e := s.pair_v (s.move.br s.time)
  rw [s.side,fix_br s.time.law s.steady] at e
  rw [dif_dot s.move.law,s.change,e,s.move.law.neg,k,neg_zero,←two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero
end Sheet
end
end Three.Umbilic
