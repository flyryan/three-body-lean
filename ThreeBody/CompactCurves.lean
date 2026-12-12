module

public import ThreeBody.Kinetic
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Compactness from a common square-root modulus of continuity -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational
variable {E : Type*} [NormedAddCommGroup E]

lemma closed_all {X : Type*} [TopologicalSpace X] {ι : Sort*} {p : X → ι → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter h

lemma closed_both {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (h : IsClosed {x | p x}) (k : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := h.inter k

def clip (t : ℝ) := min 1 (max 0 t)

lemma clip_mem (t : ℝ) : clip t ∈ unit :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma clip_eq {t : ℝ} (ht : t ∈ unit) : clip t = t := by
  rw [clip,max_eq_right ht.1,min_eq_right ht.2]

lemma clip_lip (a b : ℝ) : dist (clip a) (clip b) ≤ dist a b := by
  rw [clip,clip,Real.dist_eq,Real.dist_eq,abs_le]
  have h := le_abs_self (a-b)
  have h' := neg_le_abs (a-b)
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

def stop (x : ℝ → E) (hx : ContinuousOn x unit) : C(ℝ,E) :=
  ⟨fun t => x (clip t), hx.comp_continuous (by unfold clip; fun_prop) clip_mem⟩

lemma stop_eq {x : ℝ → E} (hx : ContinuousOn x unit) : EqOn (stop x hx) x unit :=
  fun _ ht => congrArg x (clip_eq ht)

structure Control (M : ℝ) (x : ℝ → E) : Prop where
  bound : ∀ t, ‖x t‖^2 ≤ M
  holder : ∀ a b, dist (x a) (x b) ^ 2 ≤ M*dist a b

def family (E : Type*) [NormedAddCommGroup E] (M : ℝ) := {x : C(ℝ,E) | Control M x}

variable {M : ℝ}

lemma Control.small {x : ℝ → E} (h : Control M x) (hM : 0 < M)
    {a b ε : ℝ} (hε : 0 < ε) (hd : dist a b < ε^2/M) : dist (x a) (x b) < ε := by
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  exact (h.holder a b).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hd)

lemma Control.cont {x : ℝ → E} (h : Control M x) (hM : 0 < M) : Continuous x := by
  rw [Metric.continuous_iff]
  intro a ε he
  exact ⟨ε^2/M,by positivity,fun b hb => h.small hM he hb⟩

lemma family_compact [ProperSpace E] (hM : 0 < M) : IsCompact (family E M) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [show ContinuousMap.toFun '' family E M = {x | Control M (E := E) x} by
          ext x
          exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun h => ⟨⟨x,h.cont hM⟩,h,rfl⟩⟩]
    have hc := isCompact_pi_infinite
      (fun _ : ℝ => isCompact_closedBall (0:E) (Real.sqrt M))
    apply hc.of_isClosed_subset
    · rw [show {x | Control M (E := E) x} =
        {x | (∀ t, ‖x t‖^2 ≤ M) ∧ ∀ a b, dist (x a) (x b)^2 ≤ M*dist a b} by
          ext x; exact ⟨fun h => ⟨h.bound,h.holder⟩,fun h => ⟨h.1,h.2⟩⟩]
      exact closed_both (closed_all fun t =>
        isClosed_le ((continuous_apply t).norm.pow 2) continuous_const)
        (closed_all fun a => closed_all fun b =>
          isClosed_le (((continuous_apply a).dist (continuous_apply b)).pow 2) continuous_const)
    intro x h t
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (h.bound t)
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  exact ⟨ε^2/M,by positivity,fun u hu i => i.property.small hM hε (by rwa [dist_comm])⟩

variable [InnerProductSpace ℝ E] {p : E} {x : ℝ → E} {K : ℝ}

lemma Kinetic.positive (H : Kinetic p x K) : ‖p‖^2 ≤ 2*K := by
  simpa only [H.finish,H.start,sub_zero,mul_one] using H.chord 0 left 1 right zero_le_one

lemma Kinetic.nonneg (H : Kinetic p x K) : 0 ≤ K := by
  linarith only [H.positive,sq_nonneg ‖p‖]

lemma Kinetic.control (H : Kinetic p x K) (hK : 2*K ≤ M) : stop x H.cont ∈ family E M := by
  have bound {a b : ℝ} (ha : a ∈ unit) (hb : b ∈ unit) (hle : a ≤ b) :
      dist (x a) (x b) ^ 2 ≤ M*dist a b := by
    rw [dist_comm,dist_eq_norm,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [H.chord a ha b hb hle,mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hle)]
  constructor
  · intro t
    have ht := clip_mem t
    have h := H.chord 0 left _ ht ht.1
    rw [H.start,sub_zero,sub_zero] at h
    change ‖x (clip t)‖^2 ≤ M
    linarith only [h,hK,mul_le_mul_of_nonneg_right ht.2 H.nonneg]
  intro a b
  change dist (x (clip a)) (x (clip b))^2 ≤ M * dist a b
  apply le_trans _ (mul_le_mul_of_nonneg_left (clip_lip a b) (by linarith only [H.nonneg,hK]))
  rcases le_total (clip a) (clip b) with h|h
  · exact bound (clip_mem _) (clip_mem _) h
  · rw [dist_comm,dist_comm (clip a)]
    exact bound (clip_mem _) (clip_mem _) h

lemma work_cont {X : Type*} [TopologicalSpace X] {g y : ℝ → E}
    (hg : Continuous g) (hy : Continuous y) {f : X → C(ℝ,E)} (hf : Continuous f) :
    Continuous (fun z => work g (f z) y) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => ⟪g t,f z t-y t⟫)
  exact (hg.comp continuous_snd).inner
    (((hf.comp continuous_fst).eval continuous_snd).sub (hy.comp continuous_snd))

lemma kinetic_closed {X : Type*} [TopologicalSpace X] {f : X → C(ℝ,E)} {k : X → ℝ}
    (hf : Continuous f) (hk : Continuous k) (p : E) :
    IsClosed {z | Kinetic p (f z) (k z)} := by
  rw [show {z | Kinetic p (f z) (k z)} =
    {z | f z 0 = 0 ∧ f z 1 = p ∧
      (∀ a ∈ unit, ∀ b ∈ unit, a ≤ b → ‖f z b - f z a‖^2 ≤ 2*(b-a)*k z) ∧
      ∀ y v g A, Test p y v g A → ∀ t ∈ unit,
        A 1 - work g (f z) y + ‖f z t-y t‖^2/2 ≤ k z} by
    ext z
    exact ⟨fun h => ⟨h.start,h.finish,h.chord,h.compare⟩,fun h =>
      ⟨h.1,h.2.1,(f z).continuous.continuousOn,h.2.2.1,h.2.2.2⟩⟩]
  apply closed_both (isClosed_eq (hf.eval continuous_const) continuous_const)
  apply closed_both (isClosed_eq (hf.eval continuous_const) continuous_const)
  apply closed_both
  · apply closed_all; intro a; apply closed_all; intro ha; apply closed_all; intro b
    apply closed_all; intro hb; apply closed_all; intro hab
    exact isClosed_le (((hf.eval continuous_const).sub (hf.eval continuous_const)).norm.pow 2)
      (continuous_const.mul hk)
  · apply closed_all; intro y; apply closed_all; intro v; apply closed_all; intro g
    apply closed_all; intro A; apply closed_all; intro h; apply closed_all; intro t
    apply closed_all; intro ht
    exact isClosed_le ((continuous_const.sub (work_cont h.gc h.xc hf)).add
      ((((hf.eval continuous_const).sub continuous_const).norm.pow 2).div_const _)) hk

end Variational

end ThreeBody
