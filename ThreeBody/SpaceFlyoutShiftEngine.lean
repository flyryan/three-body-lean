module

public import ThreeBody.SpaceFlyoutShiftTables

/-! # One validated polynomial for both forward and inverse observations -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Wave.Sparse Wave.Numerical Enclosures
namespace Probe
variable {n N i : ℕ} {lo hi q : ℚ} {ia ib ix : Ball} {z₀ : Wave.Numerical.Request}
  {F : Wave.Numerical.Formula} {w₀ : Query}

/-- Given a box of launch velocities, enclose the complete infinite-time
angular change. The returned interval covers the true change. -/
def drift (F : Wave.Numerical.Formula) (u : Wave.Numerical.Request) (n : ℕ)
    (b : Ball) : Ball :=
  minus (value F u n b) (margin n F.price)

def forward (F : Wave.Numerical.Formula) (u : Wave.Numerical.Request)
    (n : ℕ) (b : Ball) : Ball := plus b (drift F u n b)

def inverse (F : Wave.Numerical.Formula) (u : Wave.Numerical.Request) (n : ℕ)
    (desired : Ball) : ℕ → Ball
  | 0 => seed n
  | i+1 => minus desired (drift F u n (inverse F u n desired i))

def pack (n : ℕ) (lo hi : ℚ) : Ball :=
  plus (point n ((lo+hi)/2)) (margin n ((hi-lo)/2))

theorem pack_ok (hl : (lo:ℝ) ≤ t) (hh : t ≤ (hi:ℝ)) :
    Holds n (pack n lo hi) t := by
  have h₀ : |t - (((lo+hi)/2:ℚ):ℝ)| ≤ (((hi-lo)/2:ℚ):ℝ) := by
    push_cast
    rw [abs_le]; constructor <;> linarith only [hl,hh]
  exact convert_ball ((point_ok _ _).add (margin_ok h₀)) (by ring)

lemma end_bounds (h : Holds n ia t) : (report n ia).contains t := by
  rw [Wave.Numerical.Result.contains,report]
  simp only [readQ_eq]
  exact ⟨h.left,h.right⟩

variable (hp : 1 ≤ p) (hk : |k| ≤ 1/100000) (hn : 0 < n)
  (hd : z₀.Matches n p k) (hv : proposal ⟨sweep z₀ n,N⟩ = some F)
include hp hk hn hd hv

theorem drift_ok (hb : Holds n ib k) :
    Holds n (drift F z₀ n ib) (target p k-k) :=
  convert_ball ((value_ok (F:=F) hp hk hn hd hb).sub (error_ok hp hk hn hd hv)) (by ring)

theorem forward_ok (hb : Holds n ib k) :
    Holds n (forward F z₀ n ib) (target p k) :=
  convert_ball (hb.add (drift_ok hp hk hn hd hv hb)) (by ring)

theorem inverse_ok (ha : Holds n ia (target p k)) (i : ℕ) :
    Holds n (inverse F z₀ n ia i) k := by
  induction i with
  | zero => exact seed_ok hk
  | succ i ih =>
    rw [inverse]
    exact convert_ball (ha.sub (drift_ok hp hk hn hd hv ih)) (by ring)

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
