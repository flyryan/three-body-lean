module

public import ThreeBody.SpatialTuneShift

/-! # The signed momentum at any numbered pass depends almost linearly on launch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

def widthAt (n : ℕ) := 480+9/20*((n:ℝ)+1)

lemma width_pos (n : ℕ) : 0 < widthAt n := by unfold widthAt; positivity

lemma gain (n : ℕ) : 480 ≤ widthAt n := by
  unfold widthAt
  exact le_add_of_nonneg_right (by positivity)

lemma terminal_rate :
    Tendsto (fun s => (H.point s).j) atTop (𝓝 (terminal p k)) :=
  H.trial.arrives.comp H.ray.future

namespace Matched
variable {δ : ℝ} {F : Sweep p k} {G : Sweep q l} (K : Matched F G b δ)
include K

theorem estimate (n : ℕ) :
    |(F.reading n - G.reading n) - (k-l)| ≤ δ/128 ∧
    |(F.reading n - G.reading n) - (target p k - target q l)| ≤ 4*δ/widthAt n := by
  let s := min (F.tick n) (G.tick n)
  have hn : (n:ℝ)+1 ≤ s := le_min (F.tick_range n).1 (G.tick_range n).1
  have hs : 0 ≤ s := le_trans (by positivity) hn
  have hw : widthAt n ≤ runway b s := by
    unfold widthAt runway
    linarith only [hn,mul_le_mul_of_nonneg_right K.joint.speed hs]
  have hx := K.shifts n (s:=s) rfl
  have hv := K.joint.positive hs
  have hd := K.joint.pos
  have hu := div_le_div_of_nonneg_left hd.le (by norm_num : (0:ℝ) < 4*480)
    (mul_le_mul_of_nonneg_left ((gain n).trans hw) (by norm_num : (0:ℝ) ≤ 4))
  constructor
  · exact (abs_sub_le _ (F.spin s - G.spin s) _).trans
      ((add_le_add hx (K.equal_time hs)).trans (by linarith only [hu,hd]))
  have hr := (component _).trans
    (K.joint.residual hs F.terminal_rate G.terminal_rate)
  change |(target p k - target q l) - (F.spin s - G.spin s)| ≤ _ at hr
  rw [abs_sub_comm] at hr
  apply (abs_sub_le _ (F.spin s - G.spin s) _).trans
  apply (add_le_add hx hr).trans
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (width_pos n) hw)
  have hb := div_le_self hd.le K.joint.speed
  rw [show δ/(4*runway b s) = (δ/4)/runway b s by field_simp,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb,hd]) hv.le

end Matched

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
