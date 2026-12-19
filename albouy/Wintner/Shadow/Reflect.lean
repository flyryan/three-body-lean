module

public import Shadow.Duo

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

variable {τ : Equiv.Perm ι} {e : Bool}
omit [Fintype ι] in
lemma image_plane (f : leanOn u) (τ : Equiv.Perm ι) (x : V ℝ) (e : Bool) (a : V ℝ) :
    leanOn (Four.image τ x e a u) := by
  obtain ⟨n,k,g⟩ := f
  refine ⟨move x e n,fun h => k (move_inj x e (h.trans (move_zero x e).symm)),?_⟩
  intro i j
  rw [Four.image,Four.image,add_sub_add_left_eq_sub,←move_sub,move_dot]
  exact g _ _

lemma duo (i₀ : ι) (w : V ℝ) (s : Separate m I q v u) (h : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (hm : ∀ i, m (τ i)=m i) (hu : Linked τ x e u) :
    ∃ q' v', Duo m I q v q' v' u b (Four.image τ x e w b) := by
  let z := w
  let y := u i₀-move x e (u (τ i₀))
  let q' (t : ℝ) := Four.image τ x e (z+(t-0) • y) (q t)
  have u₁ : u=Four.image τ x e y u := linked_image hu i₀
  have g : Gives m q' u (Four.image τ x e w b) := by
    intro j
    have w₀ := ((linearMove x e).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h.tend (τ j))).const_add z
    have d : Tendsto (fun t => corrected m q' u t j) atTop (𝓝 (Four.image τ x e w b j)) :=
      w₀.congr fun t => (residual hm u₁ z q j t).symm
    intro k
    simpa only [corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm (Real.log _)] using tendsto_pi_nhds.mp d k
  have d : Tendsto (fun t => q t-q' t) atTop (𝓝 (b-Four.image τ x e w b)) := by
    refine (h.tend.sub g.tend).congr' ?_
    filter_upwards with t
    simp [corrected]
  have l : Tendsto (atScale q') atTop (𝓝 u) := by
    refine (show Tendsto (fun t => atScale q t - t⁻¹ • (q t-q' t)) atTop (𝓝 u)
      from by simpa only [zero_smul,sub_zero] using s.limit.sub (tendsto_inv_atTop_zero.smul d)).congr' ?_
    exact Eventually.of_forall fun t => by simp [atScale,smul_sub]
  exact ⟨q',_,s,⟨s.run.image hm x e z y 0,s.late,s.away,l⟩,h,g,f,
    f.mono fun _ a => image_plane a τ x e _⟩

end Shadow
