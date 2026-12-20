import SpinReadForce

/-! Signed angular momentum is the skew part of the position–momentum pairing. -/
namespace Three.SpinRead
noncomputable section
open RealPhase RealPhase.Fibre RealPhase.Data ZPlane
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {F : E → E}


omit [CharZero E] in
lemma skew {x : V E} (t : A.n ⋆₃ x=0) (y : V E) :
    A.plus x*A.minus y-A.minus x*A.plus y= -2*A.j*(A.n ⋆₃ (x ×₃ y)) := by
  have b := congrArg (fun u => u ⋆₃ y) (A.rebuild t)
  rw [add_dot,mul_dot,mul_dot] at b
  have q := A.product t y
  rw [b] at q
  unfold Axes.plus Axes.minus Axes.comp at q ⊢
  linear_combination 2*q + 2*(A.f ⋆₃ x)*(A.f ⋆₃ y)*A.jj

namespace Record
variable (r : Record m h ℓ S φ F A g)
include r

lemma angle_eq :
    (g.site A m h φ).x*F (g.site A m h φ).y+(g.site A m h φ).r*F (g.site A m h φ).d-
      ((g.site A m h φ).y*F (g.site A m h φ).x+(g.site A m h φ).d*F (g.site A m h φ).r)=
      -2*A.j*(A.n ⋆₃ (scalar φ ∘ ℓ)) := by
  rw [r.dx,r.dy,r.dr,r.dd]
  simp only [Mix.site,Axes.plus,Axes.minus]
  rw [Axes.pairing _ _ _ _ r.momentum.1 r.momentum.2,
    Axes.pairing _ _ _ _ r.momentum.1 r.momentum.2,←r.angular,dot_add]
  have u := skew r.nx (φ ∘ m.P₁)
  have v := skew r.ny (φ ∘ m.P₂)
  unfold Axes.plus Axes.minus at u v
  linear_combination u+v

lemma spin :
    (g.site A m h φ).x*F (g.site A m h φ).y+(g.site A m h φ).r*F (g.site A m h φ).d-
      ((g.site A m h φ).y*F (g.site A m h φ).x+(g.site A m h φ).d*F (g.site A m h φ).r)
        ∈ A.base (scalar φ) := by
  rw [r.angle_eq]
  let B := A.base (scalar φ)
  have k (i) : A.n i*(scalar φ ∘ ℓ) i∈B := B.mul_mem (A.axis_n i) (A.real (ℓ i))
  exact B.mul_mem (B.mul_mem (B.neg_mem (by simp)) A.axis_j)
    (B.add_mem (B.add_mem (k 0) (k 1)) (k 2))

end Record

end
end Three.SpinRead
