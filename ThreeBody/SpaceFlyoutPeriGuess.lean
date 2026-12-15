module

public import ThreeBody.SpaceFlyoutPeriRequest

/-! # Transfer any successful estimate to the signed inverse problem -/
@[expose] public section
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
open Search (noise)
open Wave.Numerical Enclosures
namespace Demand

structure Guess where
  bits : ℕ
  value : ℚ
  deriving Repr, Inhabited

def Guess.covers (u : Guess) (k : ℝ) : Prop :=
  |k - (u.value:ℝ)| ≤ (noise u.bits:ℝ)

/-- Count the bits already available, stopping at the requested accuracy.
On failure use the a priori smallness bound at zero. -/
def choose (z : Wave.Numerical.Result) : ℕ → Guess
  | 0 => ⟨17,0⟩
  | i+1 => if 17 < i+1 ∧ z.hi-z.lo ≤ 2*noise (i+1) then ⟨i+1,(z.lo+z.hi)/2⟩ else choose z i

lemma origin (hk : |k| ≤ 1/200000) : Guess.covers ⟨17,0⟩ k := by
  simp only [Guess.covers,noise,Rat.cast_zero,sub_zero]
  exact hk.trans (by norm_num [noise])

theorem choose_ok {z : Wave.Numerical.Result} (hk : |k| ≤ 1/200000) (h : z.contains k) (i : ℕ) :
    (choose z i).covers k := by
  induction i with
  | zero => exact origin hk
  | succ i ih =>
    rw [choose]
    split
    next h₀ =>
      have ht : (z.hi:ℝ) - (z.lo:ℝ) ≤ 2*(noise (i+1):ℝ) := by
        exact_mod_cast h₀.2
      simp only [Guess.covers,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,abs_le]
      constructor <;> linarith only [ht,h.1,h.2]
    next => exact ih

structure Budget where
  work : ℕ
  order : ℕ
  rounds : ℕ
  deriving Repr, Inhabited

def seed (w : Query) (V : Budget) (i : ℕ) : Guess :=
  match w.run V.work V.order V.rounds with
  | some z => choose z i
  | none => ⟨17,0⟩

theorem seed_ok {w : Query} (hw : w.valid = true) (V : Budget) (i : ℕ) :
    (seed w V i).covers (curve hw).tuned := by
  have G := curve hw
  have ht := (G.chosen (Classical.choice (G.pull G.result.1))).tiny_k
  unfold seed
  split
  next z h₀ => exact choose_ok ht ((Query.run_ok h₀).2 (fits hw)) i
  next => exact origin ht

def Guess.advance (d : Tune.Dial) (u : Guess) : ℕ → ℚ
  | 0 => u.value
  | i+1 => Tune.improve d (known 0) (u.bits+7*i) (advance d u i)

theorem Guess.advance_ok {d : Tune.Dial} (G : Tune.Slice d φ)
    (h₀ : Slow.selects (φ k) k) {u : Guess} (hu : u.covers k) (i : ℕ) :
    |(u.advance d i:ℝ)-k| ≤ (noise (u.bits+7*i):ℝ) := by
  have hh : Tune.Matches φ (known 0).val k := by
    rw [Tune.Matches,Number.val_known,Rat.cast_zero]
    exact ⟨h₀.small.le,h₀.target_eq⟩
  induction i with
  | zero => rw [advance,abs_sub_comm,Nat.mul_zero,Nat.add_zero]; exact hu
  | succ i ih =>
    rw [advance,show u.bits+7*(i+1) = u.bits+7*i+7 by omega]
    exact Tune.improve_ok G hh ih

end Demand

end Tidal.Shooting.Depth

end ThreeBody.Space
