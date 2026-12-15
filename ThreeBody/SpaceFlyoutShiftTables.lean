module

public import ThreeBody.SpaceFlyoutShiftCost

/-! # Verified launch evaluation without the zero-spin hypothesis -/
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

lemma freq_bounds (hk : |k| ≤ 1/100000) :
    1/2 ≤ frequency k ∧ frequency k ≤ 1 := by
  have ht := sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2
  rw [frequency]
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  · simpa using Real.sqrt_le_sqrt
      (show 1-k^2/4 ≤ (1:ℝ) by linarith [sq_nonneg k])

lemma tables (hn : 0 < n) (hp : 1 ≤ p) (hk : |k| ≤ 1/100000)
    (ha : Holds n ia p) (hb : Holds n ib k) : Models (make n ia ib) n p k := by
  have hu := convert_ball (product_ok hb (point_ok n (1/2))) (y:=k/2) (by push_cast;ring)
  have hf := sqrt_ok ((unit_ok n).sub (product_ok hu hu))
  have hf' := convert_ball hf (y:=frequency k) (by rw [frequency];congr 1;ring)
  obtain ⟨h₁,h₂⟩ := freq_bounds hk
  have hi := invert_ok hf' ((half hn).trans h₁)
  have hd : 1 ≤ p/frequency k := (one_le_div (by linarith : 0 < frequency k)).mpr (h₂.trans hp)
  refine ⟨table_ok ?_,table_ok ?_,signed_ok ?_ ((half hn).trans (by linarith)),
    table_ok ?_,table_ok ?_,hi⟩
  · exact convert_ball (product_ok (hf'.sub hu) (five hn)) (by rw [left,div_eq_mul_inv _ (√5)])
  · exact convert_ball (product_ok (hf'.add hu) (five hn)) (by rw [right,div_eq_mul_inv _ (√5)])
  · exact convert_ball (product_ok ha hi) (div_eq_mul_inv _ _).symm
  · exact convert_ball (product_ok (product_ok hb hf') (point_ok n (3/4))) (by push_cast;ring)
  · exact convert_ball (product_ok (product_ok hi hi) (point_ok n (1/500))) (by
      have hfpos : 0 < frequency k := by linarith
      push_cast;field_simp)

def seed (n : ℕ) := margin n (1/100000)

lemma seed_ok (hk : |k| ≤ 1/100000) : Holds n (seed n) k := by
  apply margin_ok
  push_cast
  exact hk

def sweep (u : Wave.Numerical.Request) (n : ℕ) : Speed :=
  let a := u.velocity n (seed n)
  ⟨max 1 (readQ n (lower a)),readQ n (upper a)⟩

lemma sweep_ok (hp : 1 ≤ p) (hk : |k| ≤ 1/100000) (hd : z₀.Matches n p k) (hn : 0 < n) :
    (sweep z₀ n).Allows p := by
  have hu := Wave.Numerical.Request.speed_ok hd hn hp (seed_ok hk)
  rw [Speed.Allows,sweep]
  dsimp only
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left 1 _),?_,?_⟩
  · rw [Rat.cast_max,Rat.cast_one,readQ_eq]
    exact max_le hp hu.left
  · rw [readQ_eq]
    exact hu.right

def value (F : Wave.Numerical.Formula) (u : Wave.Numerical.Request) (n : ℕ) (input : Ball) : Ball :=
  let c := memo (direct n (u.velocity n input) input)
  c.evaluate n F.poly

theorem value_ok (hp : 1 ≤ p) (hk : |k| ≤ 1/100000) (hn : 0 < n)
    (hd : z₀.Matches n p k) (hb : Holds n ib k) :
    Holds n (value F z₀ n ib) (delta F p k) := by
  simp only [value,Wave.Numerical.memo_eq,direct_eq]
  exact Cache.evaluate_ok (tables hn hp hk (Wave.Numerical.Request.speed_ok hd hn hp hb) hb) F.poly

theorem error_ok (hp : 1 ≤ p) (hk : |k| ≤ 1/100000) (hn : 0 < n)
    (hd : z₀.Matches n p k) (hv : proposal ⟨sweep z₀ n,N⟩ = some F) :
    Holds n (margin n F.price) (k+delta F p k-target p k) :=
  margin_ok (proposal_ok hp (sweep_ok hp hk hd hn) hk hv)

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
