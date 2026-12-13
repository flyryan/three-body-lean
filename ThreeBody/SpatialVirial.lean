module

public import ThreeBody.SpatialNewton

/-! # A single scalar comparison that remains valid across binary collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def reduced (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) :=
  radial (z s) - e * clock M e z s

namespace Run
variable (H : Run M e z)
include H

lemma inertia_rate (hc : Clear z t) :
    HasDerivAt (fun s => inertia M (z s)) (2 * radial (z t) * tick M e (z t)) t := by
  convert! M.spread_deriv (H.position_rate t) using 1
  rw [Masses.inward,← (H.valid t).radial_eq hc]
  simp only [Masses.relative,Prod.smul_fst,Prod.smul_snd,←smul_sub,real_inner_smul_right]
  ring

lemma reduced_rate (hc : Clear z t) :
    HasDerivAt (reduced M e z) (M.spread (vel M (z t))/2 * tick M e (z t)) t := by
  obtain ⟨F,hf⟩ := M.exists_euler
  let P := massColumns F (place M e z) (speed M e z)
  let τ := clock M e z
  have h₁ : Sundman.ordinary (place M e z (τ t)) := by
    rw [(H.sync t).1]
    exact (H.valid t).ordinary.mpr hc
  have h₂ : P.h F.frame (τ t) = e := by
    have he := H.energy h₁
    rw [M.energy_eq hf] at he
    exact he
  have hd := (H.equations hf ⟨t,rfl⟩ h₁).radial
  have hg : (fun s => radial (z s)) =ᶠ[𝓝 t] P.radial ∘ τ := by
    filter_upwards [(clear_open H.full.cont).mem_nhds hc] with s hs
    rw [← (H.valid s).radial_eq hs,←(H.sync s).1,←(H.sync s).2]
    exact M.relative_eq hf _ _
  have hk : HasDerivAt (fun s => radial (z s))
      (Dynamics.rate F.frame 0 1 P (τ t) * tick M e (z t)) t :=
    (hd.comp t (H.clock_deriv t)).congr_of_eventuallyEq hg
  have hn : F.frame.Regular (P.x (τ t)) (P.y (τ t)) := Sundman.regular_columns F h₁
  have hv : M.spread (vel M (z t)) = P.energy2 (τ t) := by
    rw [←(H.sync t).2]
    exact M.spread_eq hf _
  convert! hk.sub ((H.clock_deriv t).const_mul e) using 1
  rw [Dynamics.rate,F.frame.matrix_zero,F.frame.force_self hn,hv]
  unfold Euler.Path.h at h₂
  linarith only [congrArg (· * tick M e (z t)) h₂]

lemma reduced_mono (hs : 0 ≤ s) (ht : s ≤ t) :
    reduced M e z s ≤ reduced M e z t := by
  have hh : Continuous (reduced M e z) :=
    (radial_continuous.comp H.full.cont).sub (continuous_const.mul H.clock_cont)
  apply (H.pieces t).compare hs le_rfl ht hh.continuousOn
  intro u _ hv
  refine ⟨_,?_,H.reduced_rate hv⟩
  obtain ⟨F,hf⟩ := M.exists_euler
  rw [M.spread_eq hf]
  exact mul_nonneg (by positivity) (tick_nn _ _ _)

lemma clock_nn (ht : 0 ≤ t) : 0 ≤ clock M e z t := by
  simpa only [clock_zero] using H.increasing.monotone ht

lemma radial_floor (hb : ∀ t, clock M e z t ≤ c) (ht : 0 ≤ t) :
    radial (z 0) - |e| * c ≤ radial (z t) := by
  have hh := H.reduced_mono le_rfl ht
  rw [reduced,reduced,clock_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (hb t) (abs_nonneg e),
    mul_le_mul_of_nonneg_right (neg_le_abs e) (H.clock_nn ht)]

lemma drop_bound (hb : ∀ t, clock M e z t ≤ c) (hs : 0 ≤ s) (ht : s ≤ t) :
    2 * (radial (z 0) - |e| * c) * (clock M e z t - clock M e z s) ≤
      inertia M (z t) - inertia M (z s) := by
  let B := 2 * (radial (z 0) - |e| * c)
  have hh : inertia M (z s) - B * clock M e z s ≤ inertia M (z t) - B * clock M e z t := by
    apply (H.pieces t).compare hs le_rfl ht
      (((inertia_cont M).comp H.full.cont).continuousOn.sub
        (continuousOn_const.mul H.clock_cont.continuousOn))
    intro u hu hc
    have hd := (H.inertia_rate hc).sub ((H.clock_deriv u).const_mul B)
    refine ⟨_,?_,hd⟩
    unfold B
    linarith only [mul_le_mul_of_nonneg_right (H.radial_floor hb (hs.trans hu.1.le))
      (tick_nn M e (z u))]
  unfold B at hh
  linarith only [hh]

end Run

end ThreeBody.Space
