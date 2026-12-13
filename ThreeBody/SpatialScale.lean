module

public import ThreeBody.SpaceSmooth
public import ThreeBody.EscapeGlobal

/-! # A complete change of parameter on the spatial phase space -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

/-- A smooth bound for the square of the product norm. -/
def sizeSq (p : Phase) := R p + ‖p.2.1‖^2 + ‖p.2.2.1‖^2 + ‖p.2.2.2‖^2

lemma norm_square_le (p : Phase) : ‖p‖^2 ≤ sizeSq p := by
  have h (x y : ℝ) : (max x y)^2 ≤ x^2 + y^2 := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  simp only [Prod.norm_def,sizeSq,R,r₁,r₂,r₃]
  refine (h _ _).trans ?_
  have hh (x y z : ℝ) : (max x (max y z))^2 ≤ x^2 + (y^2 + z^2) :=
    (h _ _).trans (add_le_add_right (h _ _) _)
  exact (add_le_add (hh _ _ _) (hh _ _ _)).trans_eq (by ring)

lemma sizeSq_smooth (p : Phase) : ContDiffAt ℝ 1 sizeSq p := by
  have hr := R_smooth p
  unfold sizeSq
  simp only [← real_inner_self_eq_norm_sq]
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · apply ContDiffAt.add hr
      exact ContDiffAt.inner ℝ (by fun_prop) (by fun_prop)
    exact ContDiffAt.inner ℝ (by fun_prop) (by fun_prop)
  exact ContDiffAt.inner ℝ (by fun_prop) (by fun_prop)

def rateR (p v : Phase) : ℝ :=
  2 * ⟪p.1.1,v.1.1⟫ + 2 * ⟪p.1.2.1,v.1.2.1⟫ + 2 * ⟪p.1.2.2,v.1.2.2⟫

lemma R_deriv (h : HasDerivAt z q t) :
    HasDerivAt (fun s => R (z s)) (rateR (z t) q) t :=
  by
    have h₁ : HasDerivAt (fun s => (z s).1.1) q.1.1 t := h.fst.fst
    have h₂ : HasDerivAt (fun s => (z s).1.2.1) q.1.2.1 t := h.fst.snd.fst
    have h₃ : HasDerivAt (fun s => (z s).1.2.2) q.1.2.2 t := h.fst.snd.snd
    exact (h₁.norm_sq.add h₂.norm_sq).add h₃.norm_sq

lemma rateR_smul (p q : Phase) (k : ℝ) : rateR p (k • q) = k * rateR p q := by
  simp only [rateR,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right]
  ring

def leak (M : Masses) (e : ℝ) (p : Phase) := -rateR p (field M e p) / (R p)^2

lemma leak_deriv (h : HasDerivAt z (k • field M e (z t)) t) (hr : 0 < R (z t)) :
    HasDerivAt (fun s => (R (z s))⁻¹) (k * leak M e (z t)) t := by
  have hh := (R_deriv h).inv hr.ne'
  rw [rateR_smul,neg_mul_eq_mul_neg,mul_div_assoc] at hh
  exact hh

attribute [local fun_prop] ContDiffAt.inner

lemma leak_smooth (M : Masses) (e : ℝ) (hp : 0 < R p) :
    ContDiffAt ℝ 1 (leak M e) p := by
  have hf := field_smooth M e hp
  apply ContDiffAt.div _ ((R_smooth p).pow 2) (pow_ne_zero _ hp.ne')
  unfold rateR
  fun_prop

def weight (M : Masses) (e : ℝ) (p : Phase) :=
  1 + sizeSq (field M e p) + (leak M e p)^2 + (vol p)^2

def β (M : Masses) (e : ℝ) (p : Phase) := (weight M e p)⁻¹
def flow (M : Masses) (e : ℝ) (p : Phase) := β M e p • field M e p
def tick (M : Masses) (e : ℝ) (p : Phase) := β M e p * vol p

lemma sizeSq_nonneg (p : Phase) : 0 ≤ sizeSq p :=
  (sq_nonneg _).trans (norm_square_le p)

lemma weight_pos (M : Masses) (e : ℝ) (p : Phase) : 0 < weight M e p := by
  have := sizeSq_nonneg (field M e p)
  unfold weight
  positivity

lemma β_pos (M : Masses) (e : ℝ) (p : Phase) : 0 < β M e p :=
  inv_pos.mpr (weight_pos _ _ _)

lemma β_smooth (M : Masses) (e : ℝ) (hp : 0 < R p) : ContDiffAt ℝ 1 (β M e) p := by
  apply ContDiffAt.inv _ (weight_pos M e p).ne'
  have ha := (sizeSq_smooth _).comp p (field_smooth M e hp)
  exact (((contDiffAt_const.add ha).add ((leak_smooth M e hp).pow 2)).add ((vol_smooth p).pow 2))

lemma flow_smooth (M : Masses) (e : ℝ) (hp : 0 < R p) : ContDiffAt ℝ 1 (flow M e) p :=
  (β_smooth M e hp).smul (field_smooth M e hp)

lemma tick_smooth (M : Masses) (e : ℝ) (hp : 0 < R p) : ContDiffAt ℝ 1 (tick M e) p :=
  (β_smooth M e hp).mul (vol_smooth p)

end ThreeBody.Space
