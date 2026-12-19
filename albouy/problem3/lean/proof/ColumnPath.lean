import MoveAlgebra

/-! Polynomial paths in the column span. Multiplication by their
determinant avoids poles, including at singular endpoints. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open Polynomial

lemma law_derivative : Law (Polynomial.derivative : ℝ[X] → ℝ[X]) :=
  ⟨fun _ _ => derivative_add,fun _ _ => derivative_mul⟩

lemma rule_eq {B : Type} [CommRing B] {ψ : R →+* B} {D E : R → B}
    (u : Rule ψ D) (v : Rule ψ E)
    (m : ∀ z, D (MvPolynomial.C z)=E (MvPolynomial.C z))
    (l : ∀ i, D (Xd i)=E (Xd i)) (r : ∀ i, D (Yd i)=E (Yd i)) :
    ∀ f, D f=E f := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C z => exact m z
  | add x y a b => rw [u.add,v.add,a,b]
  | mul_X x i a =>
    have e : D (MvPolynomial.X i)=E (MvPolynomial.X i) := by
      cases i with | inl i => exact l i | inr i => exact r i
    rw [u.mul,v.mul,a,e]

variable (a b c d : ℝ) (x y : V ℝ)

def pencil : R →+* ℝ[X] :=
  MvPolynomial.eval₂Hom C (pack
    (fun i => C (x i)+X*(C a*C (x i)+C b*C (y i)))
    (fun i => C (y i)+X*(C c*C (x i)+C d*C (y i))))
def disc : ℝ[X] := 1+(C a+C d)*X+(C a*C d-C b*C c)*X^2
def diag1 : ℝ[X] := C a+(C a*C d-C b*C c)*X
def diag2 : ℝ[X] := C d+(C a*C d-C b*C c)*X

lemma p_c (r) : pencil a b c d x y (MvPolynomial.C r)=C r := MvPolynomial.eval₂Hom_C _ _ _
lemma p_x (i) : pencil a b c d x y (Xd i)=C (x i)+X*(C a*C (x i)+C b*C (y i)) :=
  MvPolynomial.eval₂Hom_X' _ _ _
lemma p_y (i) : pencil a b c d x y (Yd i)=C (y i)+X*(C c*C (x i)+C d*C (y i)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma path_x (i) :
    disc a b c d*Polynomial.derivative (pencil a b c d x y (Xd i)) =
    diag1 a b c d*pencil a b c d x y (Xd i)+C b*pencil a b c d x y (Yd i) := by
  rw [p_x,p_y,disc,diag1]
  simp only [derivative_C,derivative_X,derivative_mul,derivative_add]
  ring
lemma path_y (i) :
    disc a b c d*Polynomial.derivative (pencil a b c d x y (Yd i)) =
    C c*pencil a b c d x y (Xd i)+diag2 a b c d*pencil a b c d x y (Yd i) := by
  rw [p_x,p_y,disc,diag2]
  simp only [derivative_C,derivative_X,derivative_mul,derivative_add]
  ring

lemma eval_pencil (t) (p) : (pencil a b c d x y p).eval t =
    MvPolynomial.eval (pack (x+t • (a • x+b • y)) (y+t • (c • x+d • y))) p := by
  have e : (evalRingHom t).comp (pencil a b c d x y) =
      MvPolynomial.eval (pack (x+t • (a • x+b • y)) (y+t • (c • x+d • y))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,p_c,coe_evalRingHom,eval_C,MvPolynomial.eval_C]
    · intro i
      rw [RingHom.comp_apply,coe_evalRingHom,MvPolynomial.eval_X]
      cases i with
      | inl i =>
        change (pencil a b c d x y (Xd i)).eval t=_
        rw [p_x];simp [pack,mul_add]
      | inr i =>
        change (pencil a b c d x y (Yd i)).eval t=_
        rw [p_y];simp [pack,mul_add]
  exact DFunLike.congr_fun e _

end
end Three.RealPhase.Data.Restriction
