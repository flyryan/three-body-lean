module

public import ThreeBody.SpatialProfileStatement

/-! # Recovering all the time predictions from any maximal motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable {p d e : ℝ} {f : ℝ → Triple3}
/-- The visit threshold is b² times the limiting pericenter distance on
the launch being observed. The two constants use physical time. -/
structure Episode (H : Curve φ) (a b : ℝ) : Prop where
  bands : ∀ d e, 0 < d → d < b → b < e → e < 1 → ∀ᶠ k in 𝓝[>] H.tuned,
    ∀ f, launched φ k f → Inner a b d (k-H.tuned) f ∧ Outer a b e (k-H.tuned) f
  endpoints : ∀ {u : ℕ → ℝ} {f : ℕ → ℝ → Triple3},
    (∀ j, launched φ (u j) (f j)) → Tendsto u atTop (𝓝[>] H.tuned) →
    let S := fun j => visits b (f j)
    (∀ᶠ j in atTop, IsLeast (S j) (sInf (S j)) ∧ IsGreatest (S j) (sSup (S j))) ∧
    Tendsto (fun j => √(u j-H.tuned)*sInf (S j)) atTop (𝓝 (start a b)) ∧
    Tendsto (fun j => √(u j-H.tuned)*sSup (S j)) atTop (𝓝 (finish a b)) ∧
    Tendsto (fun j => sSup (S j)/sInf (S j)) atTop (𝓝 (√((1+b)/(1-b))))

variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

theorem episode (g : Laws H c) (hp : 0 < P) (hb : 0 < b) (hb' : b < 1) :
    Episode H (c*P^2) b := by
  constructor
  · intro d e hd hd' he he'
    filter_upwards [bands F hf g hp hd hd' he he'] with k hk f h
    obtain ⟨G,rfl⟩ := identify H h
    exact hk G
  intro u f h hu
  obtain ⟨G,rfl⟩ := family H h
  exact ⟨exists_times F hf g hp hu G hb hb',first_time F hf g hp hu G hb hb',
    last_time F hf g hp hu G hb hb',ratio_times F hf g hp hu G hb hb'⟩

theorem observation (g : Laws H c) (hp : 0 < P) : Observation H (c*P^2) := by
  constructor
  · intro u v f h hu hv
    obtain ⟨G,rfl⟩ := family H h
    exact uniform_window F hf g hu G hv
  · intro u v f h hu hv hr
    obtain ⟨G,rfl⟩ := family H h
    have ht := hu.mono_right nhdsWithin_le_nhds
    have hd : ∀ᶠ j in atTop, u j ≠ H.tuned := hu.eventually self_mem_nhdsWithin
    exact ⟨side F hf g hp ht G hv hd hr,visit F hf g hp ht G hv hd hr⟩
  intro u v f h hu hm
  obtain ⟨G,rfl⟩ := family H h
  rw [Real.sqrt_mul g.positive.le,Real.sqrt_sq hp.le,mul_comm]
  exact scaled_nearest F hf g hp hu G hm

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
