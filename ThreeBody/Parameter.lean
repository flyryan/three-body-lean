module

public import ThreeBody.SoftCost
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # First variation of a continuously regularized potential -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational

lemma differentiate_average {f g : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ s t, HasDerivAt (fun r => f r t) (g s t) s) :
    HasDerivAt (fun r => ∫ t in (0:ℝ)..1, f r t) (∫ t in (0:ℝ)..1, g 0 t) 0 := by
  let J := Icc (-1:ℝ) 1
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (J ×ˢ unit)).exists_bound_of_continuousOn hg.continuousOn
  have h1 (s : ℝ) : Continuous (f s) := hc.comp (continuous_const.prodMk continuous_id)
  have h2 (s : ℝ) : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  have he : J ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) zero_lt_one
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => B) he
    (Eventually.of_forall fun s => (h1 s).aestronglyMeasurable)
    ((h1 0).intervalIntegrable 0 1) ((h2 0).aestronglyMeasurable)
    (ae_of_all _ ?_) intervalIntegrable_const (ae_of_all _ ?_)).2
  · intro t ht s hs
    rw [uIoc_of_le zero_le_one] at ht
    exact hB (s,t) ⟨hs,Ioc_subset_Icc_self ht⟩
  exact fun t _ s _ => hd s t

lemma minimum_right {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (h : ∀ s ∈ unit, f 0 ≤ f s) : 0 ≤ d := by
  have ht : Tendsto (_root_.slope f 0) (𝓝[>] (0:ℝ)) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ from fun _ hs => ne_of_gt hs))
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [slope_def_field,sub_zero]
  exact div_nonneg (sub_nonneg.mpr (h _ (Ioo_subset_Icc_self ht))) ht.1.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {δ k : ℝ} {x y u v : ℝ → E}

def accel (δ k : ℝ) (a b : E) :=
  (equal.field δ k ((a,b),(0,0))).2

lemma accel_cont {X : Type*} [TopologicalSpace X] {a b : X → E}
    (hδ : 0 < δ) (k : ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => accel δ k (a t) (b t)) := by
  have h : Continuous (fun t => ((a t,b t),((0:E),(0:E)))) :=
    (ha.prodMk hb).prodMk continuous_const
  have hh := ((equal.field_continuous (k := k) hδ).comp h).snd
  simpa only [Function.comp_def,accel] using hh

lemma mix_deriv (x u : ℝ → E) (t r : ℝ) :
    HasDerivAt (fun s => mix s x u t) (u t-x t) r := by
  convert! (((hasDerivAt_id' r).const_sub 1).smul_const (x t)).add
    ((hasDerivAt_id' r).smul_const (u t)) using 1
  module

lemma mix_cont (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun z : ℝ × ℝ => mix z.1 x u z.2) :=
  ((continuous_const.sub continuous_fst).smul (hx.comp continuous_snd)).add
    (continuous_fst.smul (hu.comp continuous_snd))

lemma vary_potential (hδ : 0 < δ) (k : ℝ)
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) (hv : Continuous v) :
    HasDerivAt (fun r => k*potential δ (mix r x u) (mix r y v))
      (-work (fun t => (accel δ k (x t) (y t)).1) x u -
        work (fun t => (accel δ k (x t) (y t)).2) y v) 0 := by
  let F (s t : ℝ) := k * equal.soft δ (mix s x u t) (mix s y v t)
  let A (s t : ℝ) := accel δ k (mix s x u t) (mix s y v t)
  let G (s t : ℝ) := ⟪(A s t).1,u t-x t⟫ + ⟪(A s t).2,v t-y t⟫
  have hc : Continuous F.uncurry :=
    continuous_const.mul (equal.soft_comp hδ (mix_cont hx hu) (mix_cont hy hv))
  have ha : Continuous A.uncurry := accel_cont hδ k (mix_cont hx hu) (mix_cont hy hv)
  have hg : Continuous G.uncurry :=
    (ha.fst.inner ((hu.sub hx).comp continuous_snd)).add
      (ha.snd.inner ((hv.sub hy).comp continuous_snd))
  have hd (s t : ℝ) : HasDerivAt (fun r => F r t) (G s t) s :=
    equal.soft_deriv (k := k) (equal.positive_dist hδ _ _)
      (mix_deriv x u t s) (mix_deriv y v t s)
  have hh := differentiate_average hc hg hd
  have h1 : (fun r => ∫ t in (0:ℝ)..1, F r t) =
      (fun r => k*potential δ (mix r x u) (mix r y v)) := by
    ext
    rw [potential,← intervalIntegral.integral_const_mul]
  rw [h1] at hh
  convert! hh using 1
  have ha0 := accel_cont hδ k hx hy
  have a1 : Continuous (fun t => ⟪(accel δ k (x t) (y t)).1,x t-u t⟫) := ha0.fst.inner (hx.sub hu)
  have a2 : Continuous (fun t => ⟪(accel δ k (x t) (y t)).2,y t-v t⟫) := ha0.snd.inner (hy.sub hv)
  have i1 := a1.intervalIntegrable (μ := volume) 0 1
  have i2 := a2.intervalIntegrable (μ := volume) 0 1
  rw [work,work,sub_eq_add_neg,← neg_add,← intervalIntegral.integral_add i1 i2,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [G,A,mix,sub_zero,one_smul,zero_smul,add_zero,inner_sub_right]
  ring

end Variational

end ThreeBody
