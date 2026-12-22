import IsoSampleLengths

/-! Express the two acceleration factors in the physical phase ring. -/
namespace Three.IsoSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


def factor (m : Data) (t : Edge) (j : Bool) : Phase :=
  let p:=sc (twin m t)
  let q:=sc (apex m t)
  let g:=sc m.G
  let i:=invVar t
  let k:=invVar (Axial.left t)
  if j then -(2*p+q)*g*k^3 else -(2*p*g*i^3+q*g*k^3)

lemma inverse (φ : Phase →+* E) (t) : φ (invVar t)=(base φ t)⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [base,←map_mul,inverses,map_one]) |>.symm

lemma projected (φ : Phase →+* E) (m : Data) (t) (j : Bool) :
    φ (factor m t j)=if j then
      IsoPair.across (scalar φ) m.G (twin m t) (apex m t) (side φ t)
    else IsoPair.along (scalar φ) m.G (twin m t) (apex m t) (base φ t) (side φ t) := by
  cases j <;> simp only [factor,Bool.false_eq_true,↓reduceIte,map_mul,map_add,
    map_neg,map_ofNat,map_pow,inverse,base,IsoPair.along,IsoPair.across,scalar,
    RingHom.comp_apply,side,div_eq_mul_inv,inv_pow]

lemma actual (v : m.Valid r) (t) (j : Bool) :
    observe (relative r) (factor m t j)=Axial.slope m t r.1 j := by
  rw [projected]
  cases j <;> simp only [Axial.slope,Bool.false_eq_true,↓reduceIte,IsoPair.across,IsoPair.along,
    scalar,RingHom.comp_apply,read_scalar v,base,side,Jacobi.root_value v]

end
end Three.IsoSample
