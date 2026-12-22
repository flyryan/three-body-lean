import EqualFrameGram

/-! Twice the oriented area vector divided by the squared side is constant. -/
namespace Three.EqualFrame
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial Ruler
variable {E : Type} [Field E] {X Y U W : V E} {D : E → E} {φ : Phase →+* E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


def normal (X Y : V E) := (2/(X ⋆₃ X)) • (X ×₃ Y)

lemma first (X Y : V E) : normal X Y ⋆₃ X=0 := by
  rw [normal,mul_dot,cross_dot_l,mul_zero]

lemma second (X Y : V E) : normal X Y ⋆₃ Y=0 := by
  rw [normal,mul_dot,cross_dot_r,mul_zero]

variable [CharZero E] (s : Shape X Y U W)
include s

theorem Shape.length : normal X Y ⋆₃ normal X Y=3 := by
  rw [normal,mul_dot,dot_mul,cross_sq,s.yy,s.xy]
  field_simp [s.nx]
  ring

theorem Shape.factor : normal X Y ×₃ X=X+Y+Y := by
  rw [normal,scaled_cross,cross_double,s.xy]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  field_simp [s.nx]
  ring

theorem Shape.still (f : Law D) (a : D ∘ X=U) (b : D ∘ Y=W) : D ∘ normal X Y=0 := by
  have i:=congrArg D (first X Y)
  have j:=congrArg D (second X Y)
  have k:=congrArg D s.length
  rw [dif_dot f,a,f.zero,dot_comm (D ∘ _)] at i
  rw [dif_dot f,b,f.zero,dot_comm (D ∘ _)] at j
  have g : D 3=0:=by rw [show (3:E)=2+1 by norm_num,f.add,dif_two f,f.one,zero_add]
  rw [dif_sq f,g] at k
  apply perp_zero (a:=X) (b:=Y) (c:=normal X Y)
  · intro n
    have z:=s.length
    change ((2/(X ⋆₃ X)) • (X ×₃ Y)) ⋆₃ normal X Y=3 at z
    rw [mul_dot,n,mul_zero] at z
    exact (by norm_num : (0:E)≠3) z
  · rw [show normal X Y ⋆₃ U=0 by rw [normal,mul_dot,s.tangent.1,mul_zero],add_zero] at i
    exact i
  · rw [show normal X Y ⋆₃ W=0 by rw [normal,mul_dot,s.tangent.2,mul_zero],add_zero] at j
    exact j
  exact (mul_eq_zero.mp k).resolve_left two_ne_zero

theorem Shape.speed (f : Law D) (a : D ∘ X=U) (b : D ∘ Y=W) :
    normal X Y ×₃ U=U+W+W := by
  have g:=congrArg (D ∘ ·) s.factor
  rwa [dif_cross f,s.still f a b,zero_cross,zero_add,dif_add f,dif_add f,a,b] at g

end
end Three.EqualFrame
