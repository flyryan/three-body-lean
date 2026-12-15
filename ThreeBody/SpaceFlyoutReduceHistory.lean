module

public import ThreeBody.SpaceFlyoutReduceAbove

/-! # A common distance scale with two different closest-pass histories -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
open Slow Depth Tidal.Shooting.Steps
open Tidal.BoundedPair (lengthAt)
open Tidal.Shooting.Tilt (mass initial)
variable {φ : ℝ → ℝ} {d k p t : ℝ} {n m : ℕ} {g : Curve φ}
  {D : Set ℝ} {f : ℝ → Triple3} {τ : ℕ → ℝ}

/-- Consequences for every physical flight. The side flag is true on the
interval with launch momentum below the tuned one. -/
structure History (g : Curve φ) (d k : ℝ) (leftSide : Prop)
    (D : Set ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) : Prop extends Report g k D f τ where
  limiting : 24/25*d^2 < liminf (lengthAt f) atTop ∧
    liminf (lengthAt f) atTop < 26/25*d^2
  regular_left : leftSide → Precision (φ k) k d D f
  decreasing : leftSide → StrictAnti (fun n => lengthAt f (τ n)) ∧
    ∀ t ≥ 0, liminf (lengthAt f) atTop < lengthAt f t
  attains : (∃ t, Hit f t) ↔ ¬leftSide
  time_bound : ∀ n : ℕ, 61 ≤ d*((n:ℝ)+1)^2 → ∀ t, Hit f t → t ≤ 6*((n:ℝ)+1)
  increasing : ¬leftSide → ∀ n m : ℕ, 61 ≤ d*((n:ℝ)+1)^2 → n < m →
    lengthAt f (τ n) < lengthAt f (τ m)
  tail : ∀ n : ℕ, 30720 ≤ d*((n:ℝ)+1)^2 →
    24/25*d^2 < lengthAt f (τ n) ∧ lengthAt f (τ n) < 26/25*d^2

/-- In both intervals we include existence and all choices of representatives. -/
structure Certified (g : Curve φ) (d k : ℝ) (leftSide : Prop) : Prop where
  exists_motion : ∃ D f τ, History g d k leftSide D f τ
  applies : ∀ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f →
    ∃ τ, History g d k leftSide D f τ

lemma history_left (w : Window g d k) (F : Sweep (φ k) k) :
    History g d k True F.D F.f F.date := by
  have h := report g F
  have he := h.attained.not.mpr w.below.le.not_gt
  refine ⟨h,w.limit F,fun _ => w.orbit F,fun _ => h.lower w.below.le,
    iff_of_false he (by simp),fun _ _ _ ht => (he ⟨_,ht⟩).elim,fun hf => (hf trivial).elim,
    fun n hn => ⟨w.floor F (F.date_pos n).le,w.ceiling F n hn⟩⟩

lemma history_right (a : Above g d k) (h : Report g k D f τ) :
    History g d k False D f τ := by
  refine ⟨h,a.limit h,False.elim,False.elim,iff_of_true (h.attained.mpr a.beyond) (by simp),
    fun _ hn _ ht => a.closest h hn ht,fun _ _ _ hn hm => a.thereafter h hn hm,
    fun _ hn => a.late h hn⟩

theorem first (w : Window g d k) : Certified g d k True := by
  obtain ⟨F⟩ := g.pull w.permitted
  refine ⟨⟨_,_,_,history_left w F⟩,?_⟩
  intro D f H
  obtain ⟨S,rfl,rfl⟩ := from_launch g w.permitted H
  exact ⟨_,history_left w S⟩

theorem second (a : Above g d k) : Certified g d k False := by
  obtain ⟨D,f,τ,h⟩ := realize g a.permitted
  refine ⟨⟨_,_,_,history_right a h⟩,?_⟩
  intro D' f' h'
  obtain ⟨τ',g'⟩ := applies g a.permitted h'
  exact ⟨_,history_right a g'⟩

variable {leftSide : Prop}
theorem History.after (h : History g d k leftSide D f τ)
    (hd : 0 < d) (hn : 30720 ≤ d*((n:ℝ)+1)^2)
    (ht : 6*(n:ℝ) < t) (hmin : IsLocalMin (lengthAt f) t) :
    24/25*d^2 < lengthAt f t ∧ lengthAt f t < 26/25*d^2 := by
  obtain ⟨i,rfl⟩ := (h.passes t ((by positivity : (0:ℝ) ≤ 6*n).trans_lt ht)).mp hmin
  have he : n ≤ i := by
    by_contra! he
    have hs : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt he
    linarith only [ht,hs,(h.dates i).2]
  exact h.tail i (hn.trans (by gcongr))

end Tidal.Shooting.Reduce

end ThreeBody.Space
