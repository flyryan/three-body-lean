import RatioRigidFinal

/-! Newton's equations on two unscaled edges from a common vertex. -/
namespace Three.RatioNewton
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


def acc (k u v r l w : E) (X Y : V E) :=
  (-((k+u)*(r⁻¹)^3)) • X+(v*(w⁻¹)^3) • (Y-X)-(v*(l⁻¹)^3) • Y

structure Edges (D : E→E) (k u v r l w : E) (X Y U P : V E) : Prop where
  law : Law D
  constant : D k=0 ∧ D u=0 ∧ D v=0
  rx : r≠0
  wz : w≠0
  xx : X ⋆₃ X=r^2
  yy : Y ⋆₃ Y=l^2
  zz : (Y-X) ⋆₃ (Y-X)=w^2
  dx : D ∘ X=U
  dy : D ∘ Y=P
  du : D ∘ U=acc k u v r l w X Y
  dp : D ∘ P=acc k v u l r w Y X

omit [CharZero E] in
lemma Edges.rescale (m : Edges D k u v r l w X Y U P) (n : L≠0)
    (h : D L=0) (Q : V E) : D ∘ (L⁻¹ • Q)=L⁻¹ • (D ∘ Q) := by
  funext i
  change D (L⁻¹*Q i)=L⁻¹*D (Q i)
  rw [prodD m.law,LineResidue.inv m.law n,h,neg_zero,zero_mul,zero_mul,zero_add]

omit [CharZero E] in
lemma left (hx : r≠0) (hw : w≠0) (n : L≠0) :
    r^3 • acc k u v r (L*r) w X Y=
    aa k u v (w/r) • X+bb v L (w/r) • (L⁻¹ • Y) := by
  funext i
  simp only [acc,aa,bb,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

omit [CharZero E] in
lemma right (hx : r≠0) (hw : w≠0) (n : L≠0) :
    r^3 • L⁻¹ • acc k v u (L*r) r w Y X=
    ee u L (w/r) • X+dd k u v L (w/r) • (L⁻¹ • Y) := by
  funext i
  simp only [acc,ee,dd,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end
end Three.RatioNewton
