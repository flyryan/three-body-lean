module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltScaling

/-! # Realizing the larger mass contrast at prescribed gravity -/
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
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Tilted
/-- The remaining requirements on a physical scale and three masses
before using the collision realization theorem. -/
structure Setting (M : Masses) (R ℓ : ℝ) (u₀ : Data) : Prop where
  far : 0<R
  cube : ℓ^3=9*gm M/2
  weight : outerMass M*R^2=1
  cusp : innerMass M*ℓ^2=Λ
  full : M.G*M.total/R^3=g₀
  marker : Inertia.marker M=g₀^2
  small : M.m₃<M.m₁
  large : M.m₁<M.m₂
  values : u₀=⟨1,Λ,z₀,0,0,V₀,a₂,g₀,M.G*M.m₁/R^3,
      (left M-right M)*(ℓ/R),left M*right M*(ℓ/R)^2⟩

lemma Units.setting {R H k : ℝ} (u₀ : Units M R H b c) (s : Data)
    (hp : 0<k) (hk : k^3=9*(g₀-H)/2) (he : g₀*(b*c*k^2)=Λ*H)
    (h₁ : c*(g₀-H)<H) (h₂ : H<b*(g₀-H))
    (hs : s=⟨1,Λ,z₀,0,0,V₀,a₂,g₀,H,(b-c)*k,b*c*k^2⟩) :
    Setting M R (k*R) s := by
  obtain ⟨ha,hb⟩ := u₀.sorted h₁ h₂
  refine ⟨u₀.radius,u₀.cube hk,u₀.weight,u₀.cusp hp he,u₀.full,u₀.marker,ha,hb,?_⟩
  rwa [u₀.single,u₀.fst,u₀.snd,mul_div_cancel_right₀ _ u₀.radius.ne']

lemma first_system {G : ℝ} (hG : 0<G) :
    ∃ (M : Masses) (R ℓ : ℝ), M.G=G ∧ Setting M R ℓ one ∧ 5*M.m₃<M.m₂ := by
  let b := (2+3*z₀)/4
  let c := (2-3*z₀)/4
  have hb : 9/10<b := by unfold b; linarith only [z_bounds.1]
  have ht : c<1/10 := by unfold c; linarith only [z_bounds.1]
  have hc : 0<c := by unfold c; linarith only [z_bounds.2]
  have hb₀ : 0<b := by linarith only [hb]
  have hbc : b+c=1 := by unfold b c; ring
  have hh : 0<h₀ := by linarith only [h_bounds.1]
  have hg : g₀-h₀=2/9 := by unfold g₀; ring
  obtain ⟨M,R,hg',u⟩ := build hG hh (by linarith only [hg]) hb₀ hc hbc
  have hL : b*c*1^2=1/16 := by
    unfold b c
    linear_combination (-3/16)*angle
  refine ⟨M,R,1*R,hg',u.setting one (by norm_num) ?_ ?_ ?_ ?_ ?_,?_⟩
  · rw [hg]; norm_num
  · rw [hL,←weight]; ring
  · rw [hg]; linarith only [ht,h_bounds.1]
  · rw [hg]; linarith only [hb,h_bounds.2]
  · rw [hL,show (b-c)*1=3*z₀/2 by unfold b c; ring]
    rfl
  apply u.transports
  rw [show M.G*(5*M.m₃)/R^3=5*(M.G*M.m₃/R^3) by ring,
    u.third_mass,u.second_mass,hg]
  linarith only [ht,hb]

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
