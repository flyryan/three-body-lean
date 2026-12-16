module

public import ThreeBody.SpaceFlyoutCoulombImpactCrossPlane

/-! # A continuum of perpendicular readings for equal partners -/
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

lemma another_normal (hx : 0<‖x‖) (hy : ¬RadialVector x y) (d : E) :
    ∃ w : E, ‖w‖=1 ∧ ⟪x,w⟫=0 ∧ ⟪y,d⟫^2≠⟪y,w⟫^2 := by
  obtain ⟨b,c,bn,cn,_,xb,xc,yb,yc⟩ := make_normal hx hy
  by_cases hz : ⟪y,d⟫=0
  · exact ⟨b,bn,xb,by rw [hz]; nlinarith⟩
  exact ⟨c,cn,xc,by rw [yc]; exact ne_of_gt (by simpa using sq_pos_of_ne_zero hz)⟩

lemma across (M : Masses) (e : ℝ) (hx : 0<‖x‖)
    (hd : ‖d‖=1) (hw : ‖w‖=1) (hz : ⟪x,d⟫=0) (hn : ⟪x,w⟫=0) (y : E) :
    seven M e x y d=seven M e x y w ∧ eighth M e x y d=eighth M e x y w ∧
    ninth M x y d=ninth M x y w := by
  have ht : tide M x d=tide M x w := by rw [tide_eq hx hd,tide_eq hx hw,hz,hn]
  simp only [seven,eighth,ninth,ht,octupole,oddPart,hz,hn,tideRate,mul_zero,zero_mul,and_self]

theorem perpendicular_split (M : Masses) (e : ℝ)
    (hx : 0<‖x‖) (hd : ‖d‖=1) (hw : ‖w‖=1)
    (hz : ⟪x,d⟫=0) (hn : ⟪x,w⟫=0)
    (hm : M.m₂=M.m₃) (hv : ⟪y,d⟫^2≠⟪y,w⟫^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y d x y w := by
  obtain ⟨h₁,h₂,h₃⟩ := across M e hx hd hw hz hn y
  exact split_odd M e hx hd hw h₁ h₂ h₃ (.inl hm) (.inl hv)

theorem transverse_interval (M : Masses) (e : ℝ)
    (hx : 0<‖x‖) (hy : ¬RadialVector x y) (hm : M.m₂=M.m₃) :
    ∃ w : ℝ → E, (∀ u∈Icc (0:ℝ) 1, ‖w u‖=1 ∧ ⟪x,w u⟫=0) ∧
      ∀ u∈Icc (0:ℝ) 1, ∀ v∈Icc (0:ℝ) 1, u≠v →
        ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y (w u) x y (w v) := by
  obtain ⟨b,c,bn,cn,bc,xb,xc,yb,yc⟩ := make_normal hx hy
  let w (u : ℝ) := u • b + √(1-u^2) • c
  have hw : ∀ u∈Icc (0:ℝ) 1, ‖w u‖=1 ∧ ⟪x,w u⟫=0 := by
    rintro u ⟨h₁,h₂⟩
    constructor
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      dsimp only [w]
      rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
        real_inner_smul_right,bc,bn,cn,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,
        sq_abs,sq_abs,Real.sq_sqrt (by nlinarith : 0≤1-u^2)]
      ring
    dsimp only [w]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,xb,xc]
    ring
  refine ⟨w,hw,?_⟩
  intro u hu v hv huv
  apply perpendicular_split M e hx (hw u hu).1 (hw v hv).1 (hw u hu).2 (hw v hv).2 hm
  simp only [w,inner_add_right,real_inner_smul_right,yc,mul_zero,add_zero,mul_pow]
  exact fun h => huv ((sq_eq_sq₀ hu.1 hv.1).mp (mul_right_cancel₀ (pow_pos yb 2).ne' h))

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
