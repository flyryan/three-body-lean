module

public import Mathlib.Analysis.Polynomial.SignRight
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # One-sided signs and the jump at a root. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

variable {x : ℝ} {p q : ℝ[X]}

/-- Sign immediately to the left, using the reflected polynomial. -/
def before (x : ℝ) (p : ℝ[X]) := signRight (-x) (p.comp (-X))

lemma left_sign (x : ℝ) (p : ℝ[X]) :
    ∀ᶠ y in 𝓝[<] x, sign (p.eval y)=before x p := by
  filter_upwards [tendsto_neg_nhdsLT.eventually
    (eventually_sign_eq_signRight (-x) (p.comp (-X)))] with y hy
  simpa only [before,eval_comp,eval_neg,eval_X,neg_neg] using hy

lemma before_zero (x : ℝ) : before x 0=0 := by simp [before]

lemma before_mul (x : ℝ) (p q : ℝ[X]) : before x (p*q)=before x p*before x q := by
  rw [before,mul_comp,signRight_mul]
  rfl

lemma before_ne_zero (x : ℝ) (hp : p≠0) : before x p≠0 := by
  apply signRight_ne_zero
  intro h
  have ht := congrArg (fun q : ℝ[X] => q.comp (-X)) h
  apply hp
  simpa [comp_assoc] using ht

lemma before_value (h : eval x p ≠ 0) : before x p = sign (eval x p) := by
  unfold before
  rw [signRight_of_eval_ne_zero] <;> simp [h]

/-- The sign change of one polynomial. -/
def jump (x : ℝ) (p : ℝ[X]) : ℤ := (signRight x p : ℤ) - (before x p : ℤ)

lemma jump_ne (h : eval x p≠0) : jump x p=0 := by
  rw [jump,before_value h,signRight_of_eval_ne_zero h,sub_self]

lemma jump_cancel (h : eval x p≠0) (e : eval x q=0) :
    jump x (p*q) + jump x (q*(-p%q)) = 0 := by
  have hv : eval x (-p%q)= -eval x p := by rw [eval_mod_eq_self_of_root e,eval_neg]
  have ht := hv ▸ neg_ne_zero.mpr h
  rw [jump,jump,before_mul,before_mul,signRight_mul,signRight_mul,
    signRight_of_eval_ne_zero h,before_value h,signRight_of_eval_ne_zero ht,before_value ht,
    hv,Left.sign_neg]
  simp only [SignType.coe_mul,SignType.coe_neg]
  ring

lemma jump_factor (x : ℝ) (p : ℝ[X]) (h : eval x p≠0) :
    jump x ((X-C x)*p) = 2*(sign (p.eval x) : ℤ) := by
  have hl : before x (X-C x)= -1 := by
    obtain ⟨y,hy,hz⟩ := ((left_sign x (X-C x)).and self_mem_nhdsWithin).exists
    rw [←hy,eval_sub,eval_X,eval_C,sign_neg (sub_neg.mpr hz)]
  have hr : signRight x (X-C x)=1 := by
    simpa using signRight_X_sub_C_pow x 1
  rw [jump,signRight_mul,before_mul,hr,hl,signRight_of_eval_ne_zero h,before_value h]
  simp only [one_mul,neg_mul,SignType.coe_neg]
  ring

end ThreeBody.Space.RootSigns
