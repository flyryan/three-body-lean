module

public import ThreeBody.SpaceRarityOptMidpoint
public import ThreeBody.SpatialTransferBoundary

/-! # Interpolating the feasible velocity and position conditions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

/-- Coordinates in a common rectangle stay there when averaged. -/
lemma between (h₁ : a≤x) (h₂ : a≤y) (hp : 0≤p) (hp' : p≤1) :
    a≤(1-p)*x+p*y := by
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left h₂ hp]

lemma below (h₁ : x≤a) (h₂ : y≤a) (hp : 0≤p) (hp' : p≤1) :
    (1-p)*x+p*y≤a := by
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left h₂ hp]

lemma hot_mix (h₁ : Hot t d) (h₂ : Hot u v) (hp : 0≤p) (hp' : p≤1) :
    Hot ((1-p)*t+p*u) ((1-p)*d+p*v) :=
  ⟨between h₁.low h₂.low hp hp',below h₁.high h₂.high hp hp',
    between h₁.left h₂.left hp hp',below h₁.right h₂.right hp hp'⟩

lemma cancel (A : Opt.Jet ℝ) (hx : x=(1-p)*t+p*u) (hy : y=(1-p)*d+p*v) :
    (1-p)*Opt.linear A (t-x) (d-y)+p*Opt.linear A (u-x) (v-y)=0 := by
  rw [hx,hy]
  unfold linear
  ring

lemma env_mix (g : Opt.Site r t d) (j : Opt.Site r u v) (hp : 0≤p) (hp' : p≤1)
    (hx : x=(1-p)*t+p*u) (hy : y=(1-p)*d+p*v)
    (hw : 29/100≤w) (hw' : w≤36/100) : 0≤secondForm r w x y := by
  have h : Hot x y := by rw [hx,hy]; exact hot_mix g.region j.region hp hp'
  have a := env_bend g.mass ⟨hw,hw'⟩ h g.region
  have b := env_bend g.mass ⟨hw,hw'⟩ h j.region
  have ht := sub_nonneg.mpr hp'
  have hc := cancel (Opt.Jet.real r w x y env) hx hy
  linarith only [hc,mul_le_mul_of_nonneg_left a ht,mul_le_mul_of_nonneg_left b hp,
    mul_nonneg ht (g.admissible _ hw hw'),mul_nonneg hp (j.admissible _ hw hw')]

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
