module

public import ThreeBody.SpaceFlyoutCoulombImpactSharpCriterion

/-! # Concrete optimal orders at every positive mass triple and every energy -/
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

theorem perpendicular_lower (M : Masses) (e : ℝ)
    (hx : 0<‖x‖) (hd : ‖d‖=1) (hw : ‖w‖=1)
    (hz : ⟪x,d⟫=0) (hn : ⟪x,w⟫=0)
    (hm : M.m₂≠M.m₃) (hv : ⟪y,d⟫≠⟪y,w⟫) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Split 14 M e e t x y d x y w := by
  obtain ⟨h₁,h₂,h₃⟩ := across M e hx hd hw hz hn y
  filter_upwards [actual M e hx y hd,actual M e hx y hw] with t hl hr
  obtain ⟨_,_,_,_,j⟩ := hl
  obtain ⟨_,_,_,_,k⟩ := hr
  have ha := j.jet13 k h₁ h₂ h₃
  apply separate j k (ha.fixed_fourteen j.regular k.regular j.sight k.sight)
  intro h
  have he := ((j.jet15 k ha).mp h).resolve_left hm
  simp only [oddSlope,hz,hn,H3,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
    zero_sub,zero_mul,sub_zero] at he
  exact hv (mul_left_cancel₀ (neg_ne_zero.mpr (by positivity))
    ((div_left_inj₀ (by norm_num : (2:ℝ)≠0)).mp he))

theorem unequal_nodal (M : Masses) (e : ℝ) (hm : M.m₂≠M.m₃) :
    let x : E := !₂[3,√6,0]
    let y : E := !₂[0,0,1]
    let d : E := !₂[1,0,0]
    ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y d x y (-d) := by
  let x : E := !₂[3,√6,0]
  let d : E := !₂[1,0,0]
  have hx : ‖x‖^2=15 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [x,Real.inner_apply,←sq]
  have hd : ‖d‖^2=1 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [d,Real.inner_apply]
  refine nodal_split M e (x:=x) (d:=d) (by nlinarith [norm_nonneg x])
    (by nlinarith [norm_nonneg d]) hm ?_ ?_
  · rw [Nodal,hx]
    norm_num [x,d,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  norm_num [oddSlope,H3,x,d,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]

theorem perpendicular_indices (M : Masses) (e : ℝ) :
    let x : E := !₂[0,1,0]
    let y : E := !₂[1,0,0]
    let w : E := !₂[0,0,1]
    (M.m₂=M.m₃ → ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y y x y w) ∧
    (M.m₂≠M.m₃ → ∀ᶠ t in 𝓝[>] (0:ℝ), Split 14 M e e t x y y x y w) := by
  intro x y w
  have hh (x : E) (h : ⟪x,x⟫=1) : ‖x‖=1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x]
  have hx : ‖x‖=1 := hh _ (by simp only [PiLp.inner_apply,Fin.sum_univ_three]
                              norm_num [x,Real.inner_apply])
  have hy : ‖y‖=1 := hh _ (by simp only [PiLp.inner_apply,Fin.sum_univ_three]
                              norm_num [y,Real.inner_apply])
  have hw : ‖w‖=1 := hh _ (by simp only [PiLp.inner_apply,Fin.sum_univ_three]
                              norm_num [w,Real.inner_apply])
  have h₁ : ⟪x,y⟫=0 := by norm_num [x,y,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  have h₂ : ⟪x,w⟫=0 := by norm_num [x,w,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  have h₃ : ⟪y,w⟫=0 := by norm_num [y,w,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  have ht : 0<‖x‖ := by rw [hx]; norm_num
  constructor
  · exact fun hm => perpendicular_split M e ht hy hw h₁ h₂ hm
      (by rw [h₃,real_inner_self_eq_norm_sq,hy]; norm_num)
  exact fun hm => perpendicular_lower M e ht hy hw h₁ h₂ hm
    (by rw [h₃,real_inner_self_eq_norm_sq,hy]; norm_num)

/-- Order sixteen is necessary even when the pair, the masses, gravity,
the centered energy and the time of the first contact are all given. -/
theorem sixteen_sharp (M : Masses) (e : ℝ) :
    ∃ x y d w, ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y d x y w := by
  rcases eq_or_ne M.m₂ M.m₃ with hm|hm
  · exact ⟨_,_,_,_,(perpendicular_indices M e).1 hm⟩
  exact ⟨_,_,_,_,unequal_nodal M e hm⟩

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
