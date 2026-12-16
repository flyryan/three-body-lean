module

public import ThreeBody.SpaceSturmStep

/-! # Right-continuous signs on finite intervals and both tails. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

def high (p : ℝ[X]) := sign p.leadingCoeff
def low (p : ℝ[X]) := high (p.comp (-X))

lemma low_formula (p : ℝ[X]) :
    low p = sign (p.leadingCoeff*(-1)^p.natDegree) := by
  simp [low,high,leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree≠0)]

lemma high_mul (p q : ℝ[X]) : high (p*q)=high p * high q := by
  rw [high,leadingCoeff_mul,sign_mul]; rfl

lemma low_mul (p q : ℝ[X]) : low (p*q)=low p * low q := by
  rw [low,mul_comp,high_mul]; rfl

lemma top_eval (p : ℝ[X]) :
    ∀ᶠ y in atTop, sign (eval y p)=high p := by
  by_cases hd : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero hd]
    simp [high]
  have hp : p≠0 := fun h => hd (by simp [h])
  have he := leadingCoeff_ne_zero.mpr hp
  have h₀ : 0<p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  rcases lt_or_gt_of_ne he with h|h
  · filter_upwards [(tendsto_atBot_of_leadingCoeff_nonpos h₀ h.le).eventually_lt_atBot 0] with y hy
    exact (sign_neg hy).trans (sign_neg h).symm
  filter_upwards [(tendsto_atTop_of_leadingCoeff_nonneg h₀ h.le).eventually_gt_atTop 0] with y hy
  exact (sign_pos hy).trans (sign_pos h).symm

lemma bottom_eval (p : ℝ[X]) :
    ∀ᶠ y in atBot, sign (eval y p)=low p := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (top_eval (p.comp (-X)))] with y hy
  simpa only [low,eval_comp,eval_neg,eval_X,neg_neg] using hy

lemma eventually_trace {l : Filter ℝ} {p : ℝ[X]} {s : SignType}
    (h : ∀ᶠ y in l, sign (eval y p)=s) (hs : p≠0 → s≠0) :
    ∀ᶠ y in l, signRight y p=s := by
  by_cases hp : p=0
  · subst p; simpa using h
  filter_upwards [h] with y hy
  have hi := sign_ne_zero.mp (hy.symm ▸ hs hp)
  exact (signRight_of_eval_ne_zero hi).trans hy

lemma top (p : ℝ[X]) : ∀ᶠ y in atTop, signRight y p=high p :=
  eventually_trace (top_eval p) (fun h => sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr h))

lemma bottom (p : ℝ[X]) : ∀ᶠ y in atBot, signRight y p=low p := by
  apply eventually_trace (bottom_eval p)
  intro h
  rw [low_formula,sign_ne_zero]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr h) (by positivity)

lemma to_left (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, signRight y p=before x p :=
  eventually_trace (left_sign x p) (before_ne_zero x)

lemma to_right (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, signRight y p=signRight x p :=
  eventually_trace (eventually_sign_eq_signRight x p) (fun hp => signRight_ne_zero hp)

end ThreeBody.Space.RootSigns
