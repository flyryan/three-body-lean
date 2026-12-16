module

public import ThreeBody.SpaceFlyoutCoulombImpactSplit

/-! # Sharp order thirteen at a nonexceptional angle for all masses and energies -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
namespace Fork
open Multipole
variable {x' y' d' : E} {P' : Triple3} {z₁ : Imprint}
lemma twelve (j : Actual M e t x y d Q V D f) (k : Actual M e' t x' y' d' Q' V' D' f')
    (hs : seven M e x y d=seven M e' x' y' d')
    (ht : eighth M e x y d=eighth M e' x' y' d') :
    Jet 12 (inertiaAt M f) t (inertiaAt M f') t := by
  obtain ⟨h₁,h₂⟩ := j.compatible k hs ht
  have hh := h₁.seven
  exact (jet_iff_read (n:=8) j.regular k.regular).mpr
    ⟨hh.size,congrArg (·/2) hh.rate,h₂.lower (by decide)⟩

theorem split_by_rate (M : Masses) (e : ℝ)
    (hx : 0<‖x‖) (hd : ‖d‖=1)
    (hy : ‖y‖^2=‖w‖^2) (hv : ⟪x,y⟫=⟪x,w⟫)
    (hz : ⟪x,d⟫≠0) (hn : ⟪y,d⟫≠⟪w,d⟫) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Split 12 M e e t x y d x w d := by
  filter_upwards [actual M e hx y hd,actual M e hx w hd] with t hl hr
  obtain ⟨Q,V,D,f,j⟩ := hl
  obtain ⟨Q',V',D',f',k⟩ := hr
  obtain ⟨hs,ht⟩ := common hx M e d hy hv
  apply separate j k (twelve j k hs ht)
  intro h
  have hn' := (h.nine j.regular k.regular j.sight.toSite k.sight.toSite).product j.sight k.sight
  rw [j.place,j.rate,k.place,k.rate] at hn'
  exact hn (mul_left_cancel₀ hz hn')

/-- Every mass triple and every real energy. Neither exceptional angle is
involved. Both spectator velocities have a nonzero out-of-plane component. -/
theorem thirteen_sharp (M : Masses) (e : ℝ) :
    let x : E := !₂[1,1,0]
    let d : E := !₂[1,0,0]
    ⟪x,d⟫≠0 ∧ ¬Nodal x d ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Split 12 M e e t x !₂[2,0,1] d x !₂[0,2,1] d := by
  let x : E := !₂[1,1,0]
  let d : E := !₂[1,0,0]
  have hx : ‖x‖^2=2 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [x,Real.inner_apply]
  have hz : ⟪x,d⟫=1 := by norm_num [x,d,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  have hd : ‖d‖^2=1 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [d,Real.inner_apply]
  have ha : ⟪x,d⟫≠0 := hz.trans_ne one_ne_zero
  have hb : ¬Nodal x d := by norm_num [Nodal,hz,hx]
  refine ⟨ha,hb,split_by_rate M e (x:=x) (d:=d) (by nlinarith [norm_nonneg x])
    (by nlinarith [norm_nonneg d]) ?_ ?_ ha ?_⟩
  · rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [Real.inner_apply]
  all_goals norm_num [x,d,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
