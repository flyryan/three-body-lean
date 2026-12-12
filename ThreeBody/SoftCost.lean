module

public import ThreeBody.Mix
public import ThreeBody.Energy
public import ThreeBody.EqualBounds

/-! # Coercivity of the softened free-duration problem -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {δ k : ℝ}

lemma Euler.soft_continuous {ι : Type*} [Fintype ι] (D : Euler ι) (hδ : 0 < δ) :
    Continuous (fun p : E × E => D.soft δ p.1 p.2) := by
  apply continuous_finsetSum
  intro i _
  have hd : Continuous (fun p : E × E => Real.sqrt (D.distSq δ p.1 p.2 i)) := by
    unfold Euler.distSq Euler.sep
    fun_prop
  exact (continuous_const (y := D.c i)).div hd
    (fun p => (Real.sqrt_pos.mpr (D.positive_dist hδ p.1 p.2 i)).ne')

lemma Euler.field_continuous {ι : Type*} [Fintype ι] (D : Euler ι) (hδ : 0 < δ) :
    Continuous (D.field (E := E) δ k) :=
  continuous_iff_continuousAt.mpr fun p => (D.vector_smooth p (D.positive_dist hδ _ _)).continuousAt

lemma Euler.soft_comp {ι : Type*} [Fintype ι] (D : Euler ι) (hδ : 0 < δ)
    {X : Type*} [TopologicalSpace X] {x y : X → E} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => D.soft δ (x t) (y t)) := by
  have h := (D.soft_continuous (E := E) hδ).comp (hx.prodMk hy)
  simpa only [Function.comp_def] using h

lemma Euler.soft_comp_on {ι : Type*} [Fintype ι] (D : Euler ι) (hδ : 0 < δ)
    {X : Type*} [TopologicalSpace X] {x y : X → E} {s : Set X}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t => D.soft δ (x t) (y t)) s := by
  have h := (D.soft_continuous (E := E) hδ).comp_continuousOn (hx.prodMk hy)
  simpa only [Function.comp_def] using h

namespace Variational

def potential (δ : ℝ) (x y : ℝ → E) :=
  ∫ t in (0:ℝ)..1, equal.soft δ (x t) (y t)

def cost (δ T K L : ℝ) (x y : ℝ → E) :=
  (K+L)/T + T * potential δ x y

structure Best (p q : E) (δ T K L : ℝ) (x y : ℝ → E) : Prop where
  time : 0 < T
  px : Kinetic p x K
  py : Kinetic q y L
  xc : Continuous x
  yc : Continuous y
  least : ∀ S K' L' u v, 0 < S → Kinetic p u K' → Kinetic q v L' →
    cost δ T K L x y ≤ cost δ S K' L' u v

variable {p q : E} {T K L B : ℝ} {x y : ℝ → E}

lemma potential_cont {X : Type*} [TopologicalSpace X] {f g : X → C(ℝ,E)}
    (hδ : 0 < δ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => potential δ (f z) (g z)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => equal.soft δ (f z t) (g z t))
  unfold Function.uncurry
  exact equal.soft_comp hδ ((hf.comp continuous_fst).eval continuous_snd)
    ((hg.comp continuous_fst).eval continuous_snd)

lemma potential_integrable (hδ : 0 < δ) (hx : ContinuousOn x unit) (hy : ContinuousOn y unit) :
    IntervalIntegrable (fun t => equal.soft δ (x t) (y t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact equal.soft_comp_on hδ hx hy

lemma basic_lower (hδ : 0 < δ) (x y : E) :
    1 / (2*Real.sqrt (δ + ‖x‖^2)) ≤ equal.soft δ x y := by
  have h : equal.c 2 / Real.sqrt (equal.distSq δ x y 2) = 1/(2*Real.sqrt (δ+‖x‖^2)) := by
    norm_num [equal,Euler.symmetric,Euler.distSq,Euler.sep]
    ring
  rw [← h,Euler.soft]
  apply Finset.single_le_sum (f := fun i => equal.c i / Real.sqrt (equal.distSq δ x y i)) _ (Finset.mem_univ (2:Fin 3))
  intro i _
  exact (div_pos (equal.pos _) (Real.sqrt_pos.mpr (equal.positive_dist hδ _ _ i))).le

lemma lower_cost (hδ : 0 < δ) (H : Kinetic p x K) (G : Kinetic q y L) :
    1 / (2*Real.sqrt (δ + 2*K)) ≤ potential δ x y := by
  have hk := H.nonneg
  have h (t : ℝ) (ht : t ∈ unit) : 1/(2*Real.sqrt (δ + 2*K)) ≤ equal.soft δ (x t) (y t) := by
    apply le_trans _ (basic_lower hδ _ _)
    have h1 := H.chord 0 left t ht ht.1
    rw [H.start,sub_zero,sub_zero] at h1
    have hh : ‖x t‖^2 ≤ 2*K := by linarith only [h1,mul_le_mul_of_nonneg_right ht.2 hk]
    gcongr
  simpa only [potential,intervalIntegral.integral_const,sub_zero,one_smul] using
    (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (potential_integrable hδ H.cont G.cont) h)

lemma cost_positive (hδ : 0 < δ) (ht : 0 < T) (H : Kinetic p x K) (G : Kinetic q y L) :
    0 < cost δ T K L x y := by
  have hk := H.nonneg
  have hl := G.nonneg
  have h := lt_of_lt_of_le (by positivity) (lower_cost hδ H G)
  unfold cost
  positivity

def timeMin (p q : E) (B : ℝ) := (‖p‖^2 + ‖q‖^2)/(2*B)
def timeMax (δ B : ℝ) := 1 + 4*B^2*(δ+2*B)

lemma coercive (hδ : 0 < δ) (ht : 0 < T) (H : Kinetic p x K) (G : Kinetic q y L)
    (hb : cost δ T K L x y ≤ B) :
    timeMin p q B ≤ T ∧ T ≤ timeMax δ B ∧ K ≤ B*timeMax δ B ∧ L ≤ B*timeMax δ B := by
  have hk := H.nonneg
  have hl := G.nonneg
  have hB := (cost_positive hδ ht H G).trans_le hb
  have hp := lower_cost hδ H G
  have hpot := lt_of_lt_of_le (by positivity) hp
  unfold cost at hb
  have hkin : K+L ≤ B*T :=
    (div_le_iff₀ ht).mp ((le_add_of_nonneg_right (mul_pos ht hpot).le).trans hb)
  have htime : T ≤ timeMax δ B := by
    unfold timeMax
    rcases le_total T 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hu : T*(1/(2*Real.sqrt (δ+2*K))) ≤ B :=
      (mul_le_mul_of_nonneg_left hp ht.le).trans
        ((le_add_of_nonneg_left (div_nonneg (add_nonneg hk hl) ht.le)).trans hb)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < 2*Real.sqrt (δ+2*K))] at hu
    have hsq := pow_le_pow_left₀ ht.le hu 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hsq
    apply le_of_mul_le_mul_right _ ht
    have hh : δ+2*K ≤ (δ+2*B)*T := by
      linarith only [hkin,hl,mul_le_mul_of_nonneg_left h hδ.le]
    linarith only [hsq,ht,mul_le_mul_of_nonneg_left hh (sq_nonneg B)]
  have hh := hkin.trans (mul_le_mul_of_nonneg_left htime hB.le)
  exact ⟨(div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    (by linarith only [H.positive,G.positive,hkin]),htime,
      by linarith only [hh,hl],by linarith only [hh,hk]⟩

end Variational

end ThreeBody
