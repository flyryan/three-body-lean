module

public import ThreeBody.SpaceFlyoutTuneDial

/-! # An interval of prescribed limiting spins with a unique inverse -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
variable {d : Dial} {g : ℝ → ℝ} {w : Number} {c : Number}

def Matches (g : ℝ → ℝ) (r k : ℝ) := |k| ≤ 1/100 ∧ Slow.target (g k) k = r

namespace Slice
variable (G : Slice d g)
include G

lemma difference (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) :
    159/160 * |k-l| ≤ |Slow.target (g k) k - Slow.target (g l) l| ∧
    |Slow.target (g k) k - Slow.target (g l) l| ≤ 161/160 * |k-l| :=
  Slow.separates (G.fast _) (G.fast _) hk hl (G.lip hk hl)

lemma continuous :
    ContinuousOn (fun k => Slow.target (g k) k) (Icc (-(1/100)) (1/100)) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  refine ⟨ε/2,by positivity,?_⟩
  intro y hy hd
  rw [Real.dist_eq] at hd ⊢
  apply (G.difference (abs_le.mpr hy) (abs_le.mpr hx)).2.trans_lt
  linarith only [hd,he]

lemma shift (hk : |k| ≤ 1/100) : |Slow.target (g k) k - k| ≤ 1/50000 := by
  obtain ⟨_,h⟩ := Slow.actual (G.fast _) hk
  exact h.initial_error

lemma unique (hk : Matches g r k) (hl : Matches g r l) : k = l := by
  have hh := (G.difference hk.1 hl.1).1
  rw [hk.2,hl.2,sub_self,abs_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hh]))

theorem inverse (hr : |r| ≤ 499/50000) : ∃! k, Matches g r k := by
  have hm := (abs_le.mp (G.shift (k:=-(1/100)) (by norm_num))).2
  have hp := (abs_le.mp (G.shift (k:=1/100) (by norm_num))).1
  have hi := abs_le.mp hr
  have he : r ∈ Icc (Slow.target (g (-(1/100))) (-(1/100)))
      (Slow.target (g (1/100)) (1/100)) :=
    ⟨by linarith only [hm,hi.1],by linarith only [hp,hi.2]⟩
  obtain ⟨k,hk,h⟩ := intermediate_value_Icc (by norm_num) G.continuous he
  have hc : Matches g r k := ⟨abs_le.mpr hk,h⟩
  exact ⟨k,hc,fun _ hl => G.unique hl hc⟩

lemma correction (hk : Matches g r k) (hl : |l| ≤ 1/100) :
    |(l-Slow.target (g l) l+r)-k| ≤ |l-k|/160 := by
  have hh := Slow.distortion (G.fast l) (G.fast k) hl hk.1 (G.lip hl hk.1)
  rw [hk.2,←abs_neg,show -((Slow.target (g l) l-r)-(l-k)) =
    (l-Slow.target (g l) l+r)-k by ring] at hh
  exact hh

end Slice

end Tune
end Enclosures

end ThreeBody.Space
