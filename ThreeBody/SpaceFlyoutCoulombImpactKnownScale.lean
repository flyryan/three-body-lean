module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownEnergy
public import ThreeBody.SpatialLiftMasses

/-! # A necessary mass ratio and angular bound at sixteen -/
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
namespace Resolution

variable {i j : Data} {R R' : ℝ}

/-- Non-identical energies can survive sixteen rows only very close
to the perpendicular direction, and the pair must be unequal. -/
lemma Reflected.unbalanced (z₀ : Reflected i j)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₆ : i.c16=j.c16) :
    i.w≠0 ∧ i.z^2+j.z^2<1/18 := by
  have hw := z₀.valid
  have hj := hw.base (Frame.vanishes12 hw (by rw [z₀.read_positive,z₀.read_negative,h₁₂]))
    (Frame.vanishes14 hw (by rw [z₀.read_positive,z₀.read_negative,h₁₄]))
    (Frame.vanishes16 hw (by rw [z₀.read_positive,z₀.read_negative,h₁₆]))
  constructor
  · intro h
    have hn := hj.negative
    change i.w*halfZ i j/i.a<0 at hn
    rw [h,zero_mul,zero_div] at hn
    exact (lt_irrefl _) hn
  have hp := hj.small
  simp only [Frame.sqU,Frame.sqV,encode,meanZ,halfZ] at hp
  linarith only [hp]

/-- The only pair geometry that can require a higher order. -/
def Outlier (M : Masses) : Prop :=
  11*(M.m₂+M.m₃)<M.m₁ ∧ M.m₂≠M.m₃

theorem Match.strict (z₀ : Match i j) (h : Lift.ScaleFor i M R ℓ)
    (h₁₂ : i.c12=j.c12) (h₁₄ : i.c14=j.c14) (h₁₆ : i.c16=j.c16)
    (he : Lift.energy i≠Lift.energy j) : Outlier M ∧ i.z^2+j.z^2<1/18 := by
  have hh := (z₀.limit h₁₂ h₁₄ h₁₆).resolve_left he
  have hw : i.w≠0 ∧ i.z^2+j.z^2<1/18 := by
    rcases z₀.either with eq|p|p
    · exact (he eq).elim
    · exact p.unbalanced h₁₂ h₁₄ h₁₆
    rw [z₀.skew,add_comm]
    exact p.unbalanced h₁₂.symm h₁₄.symm h₁₆.symm
  refine ⟨⟨?_,?_⟩,hw.2⟩
  · have hR := h.far
    have hG := M.grav
    have h₁ := M.h₁
    rw [←h.full,←h.single] at hh
    have heq : M.G*M.total/R^3/(M.G*M.m₁/R^3)=M.total/M.m₁ := by field_simp
    rw [heq,div_lt_div_iff₀ h₁ (by norm_num)] at hh
    unfold Masses.total at hh
    linarith only [hh]
  intro hq
  apply hw.1
  rw [←h.shift,Flyout.left,Flyout.right,hq,sub_self,zero_mul]

lemma matching (ha : Lift.Possible i) (hb : Lift.Possible j)
    (hu : Lift.ScaleFor i M R ℓ) (hv : Lift.ScaleFor j M R' ℓ)
    (hk : ∀ n≤16, i.coefficient n=j.coefficient n) : Match i j := by
  have he : i.I=j.I := hk 0 (by decide)
  have hR : R=R' := by
    apply (sq_eq_sq₀ hu.far.le hv.far.le).mp
    apply mul_left_cancel₀ (outer_pos M).ne'
    rw [hu.weight,hv.weight,he]
  subst R'
  have hp : i.p=j.p := by
    have hs : i.c3=j.c3 := hk 3 (by decide)
    unfold Data.c3 at hs
    rw [←he] at hs
    exact mul_left_cancel₀ (mul_pos (by norm_num) ha.size).ne' hs
  exact ⟨ha,hb,he,hu.cusp.symm.trans hv.cusp,hu.full.symm.trans hv.full,
    hu.single.symm.trans hv.single,hu.shift.symm.trans hv.shift,hu.mix.symm.trans hv.mix,hp,
    hk 6 (by decide),hk 8 (by decide),hk 10 (by decide),hk 13 (by decide)⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
