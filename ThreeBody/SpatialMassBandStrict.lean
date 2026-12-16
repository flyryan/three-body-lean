module

public import ThreeBody.SpatialMassBandMix

/-! # Strict improvement at every interior convex combination -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

def square (t d : ℝ) : ℝ := 100000*t^2+100*d^2

lemma square_pos (hn : ¬(t=u ∧ d=v)) : 0<square (t-u) (d-v) := by
  unfold square
  by_cases he : t=u
  · have hp := sub_ne_zero.mpr (show d≠v from fun h => hn ⟨he,h⟩)
    positivity
  have hp := sub_ne_zero.mpr he
  positivity

lemma gain (g : Opt.Site r t d) (j : Opt.Site r u v) (hp : 0≤p) (hp' : p≤1)
    (hx : x=(1-p)*t+p*u) (hy : y=(1-p)*d+p*v) :
    fScale*p*(1-p)*square (t-u) (d-v)≤firstForm r x y := by
  have h : Hot x y := by rw [hx,hy]; exact hot_mix g.region j.region hp hp'
  have hw : (3/10:ℝ)∈Icc (29/100) (36/100) := by constructor <;> norm_num
  have a := eqn_bend g.mass hw h g.region
  have b := eqn_bend g.mass hw h j.region
  rw [g.equation] at a
  rw [j.equation] at b
  have hc := cancel (Opt.Jet.real r (3/10) x y eqn) hx hy
  have he : fScale*p*(1-p)*square (t-u) (d-v) =
      (1-p)*(fScale*square (t-x) (d-y))+p*(fScale*square (u-x) (v-y)) := by
    rw [hx,hy]
    unfold square
    ring
  rw [he]
  unfold square
  linarith only [hc,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left b hp]

theorem strictly (g : Opt.Site r t d) (j : Opt.Site r u v) (hp : 0<p) (hp' : p<1)
    (hx : x=(1-p)*t+p*u) (hy : y=(1-p)*d+p*v) (hn : ¬(t=u ∧ d=v)) :
    ∃ s>r, Opt.Site s x y := by
  have h : Hot x y := by rw [hx,hy]; exact hot_mix g.region j.region hp.le hp'.le
  have ha := mul_pos (mul_pos (mul_pos fScale_pos hp) (sub_pos.mpr hp')) (square_pos hn)
  exact improve h g.mass (ha.trans_le (gain g j hp.le hp'.le hx hy))
    (keep g.mass h (fun _ => env_mix g j hp.le hp'.le hx hy))

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
