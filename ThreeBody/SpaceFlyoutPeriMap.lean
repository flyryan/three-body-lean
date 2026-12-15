module

public import ThreeBody.SpaceFlyoutPeriSample

/-! # A uniform inverse condition number independent of the pass -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
namespace Pass

/-- Twice the square root of distance, signed by the relative angular momentum.
The default off the domain plays no role. -/
def depth (i : Pass) (p k : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ p ∧ |k| ≤ 1/100 then
    signedRoot (i.heat (Classical.choice (sweep h.1 h.2))) (i.spin p k) else k

lemma value (i : Pass) (F : Sweep p k) :
    Value (i.heat F) (i.spin p k) (i.distance F) (i.depth p k) := by
  let h : 1 ≤ p ∧ |k| ≤ 1/100 := ⟨F.trial.fast,F.trial.small⟩
  have he := i.compare (Classical.choice (sweep h.1 h.2)) F (δ:=0) (by simp) (by simp)
  rw [zero_div] at he
  exact ⟨i.peri F,by rw [depth,dite_eq_left h,sub_eq_zero.mp (abs_nonpos_iff.mp he)]⟩

theorem distance_eq (i : Pass) (F : Sweep p k) : i.distance F = i.depth p k ^ 2/4 := by
  rw [(i.value F).square];ring

def map (i : Pass) (φ : ℝ → ℝ) (k : ℝ) := i.depth (φ k) k

variable (i : Pass) (g : Curve φ)
include g

lemma shift (hk : |k| ≤ 1/100) : |i.map φ k-k| ≤ 1/20000 := by
  obtain ⟨F⟩ := g.pull hk
  apply (abs_sub_le _ (i.spin (φ k) k) _).trans
  exact (add_le_add (i.value F).error ((i.response g).shift hk)).trans (by norm_num)

theorem secant (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) :
    |(i.map φ k-i.map φ l)-(k-l)| ≤ |k-l|/125 := by
  obtain ⟨F⟩ := g.pull hk
  obtain ⟨G⟩ := g.pull hl
  exact (i.value F).inverse (i.value G)
    ((i.compare F G le_rfl (g.shift hk hl)).trans (by linarith only [abs_nonneg (k-l)]))
    ((i.response g).ratio hk hl)

theorem slope (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) (h : l ≤ k) :
    124/125*(k-l) ≤ i.map φ k-i.map φ l ∧
    i.map φ k-i.map φ l ≤ 126/125*(k-l) := by
  have hs := i.secant g hk hl
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
  constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem strict : StrictMonoOn (i.map φ) (Icc (-(1/100)) (1/100)) := by
  intro l hl k hk h
  linarith only [(i.slope g (abs_le.mpr hk) (abs_le.mpr hl) h.le).1,h]

theorem continuous : ContinuousOn (i.map φ) (Icc (-(1/100)) (1/100)) := by
  rw [Metric.continuousOn_iff]
  intro k hk ε he
  refine ⟨ε/2,by positivity,?_⟩
  intro l hl hd
  rw [Real.dist_eq] at hd ⊢
  have hh := i.secant g (abs_le.mpr hl) (abs_le.mpr hk)
  linarith only [hd,he,hh,abs_sub_abs_le_abs_sub (i.map φ l-i.map φ k) (l-k)]

theorem unique (hd : |d| ≤ 199/20000) :
    ∃! k, |k| ≤ 1/100 ∧ i.map φ k = d := by
  have ha := (abs_le.mp (i.shift g (k:=-(1/100)) (by norm_num))).2
  have hb := (abs_le.mp (i.shift g (k:=1/100) (by norm_num))).1
  have h : d ∈ Icc (i.map φ (-(1/100))) (i.map φ (1/100)) := by
    constructor <;> linarith only [ha,hb,(abs_le.mp hd).1,(abs_le.mp hd).2]
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc (by norm_num) (i.continuous g) h
  exact ⟨k,⟨abs_le.mpr hk,he⟩,fun _ hi =>
    (i.strict g).injOn (abs_le.mp hi.1) hk (hi.2.trans he.symm)⟩

end Pass

end Tidal.Shooting.Depth

end ThreeBody.Space
