module

public import RealPatch.Dense
public import Mathlib.Order.Filter.FilterProduct

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology

/-- Germs of real functions along our choice of index filter. -/
abbrev Pool {α : Type} (l : Ultrafilter α) := Germ l.toFilter ℝ

variable {α ι : Type} {l : Ultrafilter α}

abbrev lift (l : Ultrafilter α) : (α → ℝ) →+* Pool l := Germ.coeRingHom l.toFilter

theorem lift_eq {f g : α → ℝ} : lift l f=lift l g ↔ ∀ᶠ a in l.toFilter,f a=g a :=
  Germ.coe_eq

theorem lift_zero {f : α → ℝ} : lift l f=0 ↔ ∀ᶠ a in l.toFilter,f a=0 :=
  lift_eq (g:=0)

theorem lift_ne {f : α → ℝ} (h : lift l f≠0) : ∀ᶠ a in l.toFilter,f a≠0 :=
  (l.em _).resolve_left (mt lift_zero.mpr h)

theorem represent (b : Pool l) : ∃ f : α → ℝ,lift l f=b :=
  Germ.inductionOn b fun f=>⟨f,rfl⟩

theorem inputs (x : ι → Pool l) :
    ∃ w : α → ι → ℝ, ∀ i,lift l (fun a=>w a i)=x i := by
  choose g hg using fun i=>represent (x i)
  exact ⟨fun a i=>g i a,hg⟩

open MvPolynomial

def ground (l : Ultrafilter α) : ℝ →+* Pool l where
  toFun r:=lift l (fun _=>r)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation at a tuple of representatives followed by passage to the
quotient is evaluation at the tuple in the field. -/
theorem lifted_value {x : ι → Pool l} {w : α → ι → ℝ}
    (hw : ∀ i, lift l (fun a=>w a i)=x i) (p : MvPolynomial ι ℚ) :
    lift l (fun a=>aeval (w a) p)=aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact map_ratCast (ground l) c
  | add p q h k =>
    simp only [map_add,←h,←k]
    rfl
  | mul_X p i h =>
    simp only [map_mul,aeval_X]
    rw [←h,←hw i]
    rfl

/-- Choose rational-function coordinates for the base field. -/
abbrev Base {F : Type} [Field F] [CharZero F] (x : ι → F) :=
  IntermediateField.adjoin ℚ (range x)

variable {E : Type} [Field E] [CharZero E] {x : ι → E} {y : ι → ℝ}

def shift (h : AlgebraicIndependent ℚ x) (k : AlgebraicIndependent ℚ y) :
    Base x →ₐ[ℚ] ℝ :=
  (Base y).val.comp (h.aevalEquivField.symm.trans k.aevalEquivField).toAlgHom

theorem fractions (h : AlgebraicIndependent ℚ x) (b : Base x) :
    ∃ p q : MvPolynomial ι ℚ, aeval x q≠0 ∧ b.val=aeval x p/aeval x q ∧
      ∀ y (k : AlgebraicIndependent ℚ (y : ι → ℝ)),shift h k b=aeval y p/aeval y q := by
  let f:=algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))
  obtain ⟨p,q,hq,r⟩:=IsFractionRing.div_surjective (MvPolynomial ι ℚ) (h.aevalEquivField.symm b)
  have eq {L : Type} [Field L] [CharZero L] {z : ι→L} (t : AlgebraicIndependent ℚ z) :
      (t.aevalEquivField (f p / f q)).val = aeval z p / aeval z q := by
    rw [map_div₀]
    exact congrArg₂ (·/·) (t.aevalEquivField_algebraMap_apply_coe p)
      (t.aevalEquivField_algebraMap_apply_coe q)
  refine ⟨p,q,fun e=>nonZeroDivisors.ne_zero hq (algebraicIndependent_iff.mp h q e),?_,?_⟩
  · simpa only [f,r,AlgEquiv.apply_symm_apply] using eq h
  intro y k
  change (k.aevalEquivField (h.aevalEquivField.symm b)).val=_
  rw [←r]
  exact eq k

end RealPatch
