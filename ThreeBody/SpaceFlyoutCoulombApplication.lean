module

public import ThreeBody.SpaceFlyoutCoulombRatio
public import ThreeBody.SpatialAverageExample

/-! # Logarithmic deficit at prescribed launch speed or energy -/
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
open Shooting.Tilt (Chosen initial mass)
variable {k : ℝ}

lemma unit_scale (g : Chosen v k D f)
    (m : Average.Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) ℓ θ W d) :
    11746/1000 < v^3*(4*shift mass W) ∧ v^3*(4*shift mass W) < 12261/1000 := by
  obtain ⟨h₁,h₂⟩ := Average.scaled_norm g m
  have hv := zero_lt_one.trans_le g.fast
  have hw := m.tilt.speed
  have hr : 0 < ‖v⁻¹ • W‖ := (by norm_num : (0:ℝ) < 139/140).trans_le h₁
  have he : v^3*(4*shift mass W) = 12/‖v⁻¹ • W‖^3 := by
    rw [norm_smul_of_nonneg (inv_pos.mpr hv).le,shift,
      show mass.G*mass.total=3 by norm_num [mass,Masses.total]]
    field_simp
    norm_num
  rw [he]
  constructor
  · exact lt_of_lt_of_le (b:=12/(141/140)^3) (by norm_num)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hr.le h₂ 3))
  exact lt_of_le_of_lt (b:=12/(139/140)^3)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) h₁ 3)) (by norm_num)

def Deficit (v : ℝ) (f : ℝ → Triple3) (b : ℝ) : Prop :=
  (∀ᶠ t in minima f, lengthAt f t < b/t^4) ∧
    ∃ A, 11746/1000 < v^3*A ∧ v^3*A < 12261/1000 ∧
      Tendsto (ratio f b) (minima f) (𝓝 A) ∧
      liminf (fun t => (t/log t)*(t^4 * lengthAt f t-b)) atTop = -A*b

theorem chosen (g : Chosen v k D f) :
    ∃ b, Average.Realization v k (mass.energyOf initial (Shooting.Tilt.velocity v k))
      D f b ∧ Deficit v f b := by
  obtain ⟨b,hb⟩ := Average.realize g
  obtain ⟨ℓ,θ,W,d,m,rfl⟩ := hb.formula
  have ha := (show gm mass = 2 by norm_num [gm,mass])
  have hx := m.orbit
  rw [←ha] at hx
  have hh := logarithmic (Ejection.journey g.run) g.outcome g.limit m.tilt.speed
    m.tilt.outer m.root hx
  rw [ha] at hh
  obtain ⟨hu,hw⟩ := unit_scale g m
  exact ⟨_,hb,hh.below m.tilt.speed hb.positive,_,hu,hw,hh.ratio_limit hb.positive,
    by rw [←neg_mul];exact hh.2.2⟩

theorem speed (hv : 1 ≤ v) :
    ∃ k D f b, Average.Realization v k (mass.energyOf initial (Shooting.Tilt.velocity v k))
      D f b ∧ Deficit v f b := by
  obtain ⟨k,D,f,h⟩ := Shooting.Tilt.fixed_speed hv
  exact ⟨k,D,f,chosen h⟩

theorem prescribed (he : -(2/3) ≤ e) :
    ∃ v k D f b, Average.Realization v k e D f b ∧ Deficit v f b := by
  obtain ⟨v,k,D,f,h,rfl⟩ := Shooting.Tilt.tuned he
  exact ⟨v,k,D,f,chosen h⟩

theorem unit :
    ∃ k D f e b, Average.Realization 1 k e D f b ∧ e < -(2/3) ∧
      1/25 ≤ b ∧ b ≤ 3/50 ∧ Deficit 1 f b := by
  obtain ⟨k,D,f,h,he⟩ := Shooting.Tilt.unit_speed
  obtain ⟨b,hb,hd⟩ := chosen h
  have hs : 1/25 ≤ b ∧ b ≤ 3/50 := by simpa only [one_pow,one_mul] using hb.scale
  exact ⟨k,D,f,_,b,hb,he,hs.1,hs.2,hd⟩

end Tidal.LongRange

end ThreeBody.Space
