module

public import RealPatch.Values
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology
variable {α ι : Type} {l : Ultrafilter α} {x : ι → Pool l}
  {w : α → ι → ℝ}

lemma ratio (h : AlgebraicIndependent ℚ x) (hw : ∀ i, lift l (fun a=>w a i)=x i)
    (b : Base x) : ∃ f : (ι→ℝ)→ℝ,
      lift l (fun a=>f (w a))=b.val ∧
      (∀ᶠ a in l.toFilter, ContinuousAt f (w a)) ∧
      ∀ y (k : AlgebraicIndependent ℚ (y : ι→ℝ)),f y=shift h k b := by
  obtain ⟨p,q,hq,r,s⟩:=fractions h b
  refine ⟨fun y=>MvPolynomial.aeval y p/MvPolynomial.aeval y q,?_,?_,fun y k=>(s y k).symm⟩
  · rw [r,←lifted_value hw p,←lifted_value hw q]
    rfl
  · have b₀ : lift l (fun a=>MvPolynomial.aeval (w a) q)≠0 := by rwa [lifted_value hw]
    filter_upwards [lift_ne b₀] with a ha
    exact (continuous_values p).continuousAt.div (continuous_values q).continuousAt ha

open Polynomial

/-- One polynomial model, continuous at almost every representative with
respect to the chosen ultrafilter. It tracks both the root test and the
simple-root test, and specializes correctly at every independent tuple. -/
def Models (h : AlgebraicIndependent ℚ x) (w : α → ι → ℝ)
    (p : (Base x)[X]) (f : (ι→ℝ) → ℝ[X]) : Prop :=
  (∀ y (k : AlgebraicIndependent ℚ (y : ι→ℝ)), f y=p.map (shift h k).toRingHom) ∧
  (∀ᶠ a in l.toFilter, ∀ t, ContinuousAt (fun y=>(f y).eval t) (w a)) ∧
  ∀ v : α→ℝ,
    lift l (fun a=>(f (w a)).eval (v a))=p.eval₂ (Base x).val.toRingHom (lift l v) ∧
    lift l (fun a=>(derivative (f (w a))).eval (v a))=
      (derivative p).eval₂ (Base x).val.toRingHom (lift l v)

variable {h : AlgebraicIndependent ℚ x} {p q : (Base x)[X]} {f g : (ι→ℝ)→ℝ[X]}

lemma Models.add (a : Models h w p f) (b : Models h w q g) :
    Models h w (p+q) (fun y=>f y+g y) := by
  refine ⟨fun y k=>by dsimp only; rw [a.1 y k,b.1 y k,Polynomial.map_add],?_,?_⟩
  · filter_upwards [a.2.1,b.2.1] with u hu hv t
    simp only [eval_add]
    exact (hu t).add (hv t)
  intro v
  simp only [map_add,eval_add,eval₂_add,←(a.2.2 v).1,←(a.2.2 v).2,
    ←(b.2.2 v).1,←(b.2.2 v).2]
  exact ⟨rfl,rfl⟩

lemma Models.mul_X (a : Models h w p f) :
    Models h w (p*X) (fun y=>f y*X) := by
  refine ⟨fun y k=>by dsimp only; rw [a.1 y k,Polynomial.map_mul,Polynomial.map_X],?_,?_⟩
  · filter_upwards [a.2.1] with u hu t
    simp only [eval_mul,eval_X]
    exact (hu t).mul continuousAt_const
  intro v
  simp only [derivative_mul,derivative_X,mul_one,eval_add,eval_mul,eval_X,
    eval₂_add,eval₂_mul,eval₂_X,←(a.2.2 v).1,←(a.2.2 v).2]
  exact ⟨rfl,rfl⟩

theorem models (h : AlgebraicIndependent ℚ x) (hw : ∀ i, lift l (fun a=>w a i)=x i)
    (p : (Base x)[X]) : ∃ f, Models h w p f := by
  induction p using Polynomial.induction_on with
  | C b =>
    obtain ⟨f,s,k,j⟩:=ratio h hw b
    refine ⟨fun y=>C (f y),fun y hy=>by dsimp only; rw [j y hy,Polynomial.map_C];rfl,?_,?_⟩
    · filter_upwards [k] with a ha t
      simpa only [eval_C] using ha
    intro v
    simp only [derivative_C,eval_C,eval₂_C,eval_zero,eval₂_zero]
    exact ⟨s,rfl⟩
  | add _ _ a b =>
    obtain ⟨_,i⟩:=a
    obtain ⟨_,j⟩:=b
    exact ⟨_,i.add j⟩
  | monomial n b a =>
    obtain ⟨_,i⟩:=a
    rw [pow_succ,←mul_assoc]
    exact ⟨_,i.mul_X⟩

end RealPatch
