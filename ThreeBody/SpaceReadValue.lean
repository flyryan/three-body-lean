module

public import ThreeBody.SpaceReadOrder

/-! # Reading all twenty-six coordinates from one finite rational polynomial -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

lemma horner_error (hq : |q| < 1) (hn : 0 < w.size)
    (hw : ∀ j < w.size,
      ‖coeffs M e I j - (getPoint w j).real‖ ≤ 2*(Search.noise (digits q hq n):ℝ)) :
    ‖partialState (coeffs M e I) q w.size - (evalRat w q).real‖ ≤
      (Search.noise (n+1):ℝ) := by
  rw [evalRat_eq hn,Horizon.Shared.evaluate,show (values w).size = w.size from Array.size_map,partialState,partialState,
    ←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  let s : ℝ := (Search.noise (n+1):ℝ)
  refine le_trans (b := ∑ j ∈ Finset.range w.size, |(q:ℝ)|^j * ((1-|(q:ℝ)|)*s)) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_pow,←real_get]
    exact mul_le_mul_of_nonneg_left ((hw j (Finset.mem_range.mp hj)).trans
      (digits_ok hq n)) (by positivity)
  rw [←Finset.sum_mul,←mul_assoc]
  have h : ∑ j ∈ Finset.range w.size, |(q:ℝ)|^j * (1-|(q:ℝ)|) ≤ 1 := by
    rw [←Finset.sum_mul]
    linarith only [geom_sum_mul |(q:ℝ)| w.size,show 0 ≤ |(q:ℝ)|^w.size by positivity]
  rw [←Finset.sum_mul] at h
  exact (mul_le_mul_of_nonneg_right h (Search.noise_pos _).le).trans_eq (one_mul _)

def readPoint (c : Circuit.Plan) (d : Input) (h : Horizon.Shared.Ready c d) (q : ℚ)
    (hq : |q| < 1) (n : ℕ) : Point :=
  let w := sampleTable c d h (order q hq n) (digits q hq n)
  evalRat w.1 q

theorem readPoint_error (hd : Describes d M e (width M e) I)
    (hv : DiskData v (coeffs M e I)) (h : Horizon.Shared.Ready c d) (hq : |q| < 1) (n : ℕ) :
    ‖v q - (readPoint c d h q hq n).real‖ ≤ (Search.noise n:ℝ) := by
  let m := order q hq n
  let w := (sampleTable c d h m (digits q hq n)).1
  have hw : w.size = m := (sampleTable_ok hd h m (digits q hq n)).1
  have hp : 0 < w.size := hw.symm ▸ order_pos hq n
  have he : ‖partialState (coeffs M e I) q w.size - (evalRat w q).real‖ ≤
      (Search.noise (n+1):ℝ) := by
    exact horner_error hq hp (by rw [hw]; exact (sampleTable_ok hd h m (digits q hq n)).2)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (partialState (coeffs M e I) q w.size) _).trans ?_
  have ht := (hv.tail (le_refl |(q:ℝ)|) (interior hq) w.size).trans
    (show seriesRemainder |(q:ℝ)| w.size ≤ (Search.noise (n+1):ℝ) by
      rw [hw]; exact order_bound hq n)
  exact (add_le_add ht he).trans_eq (by rw [cast_noise,cast_noise,pow_succ]; ring)

lemma sample_diff (A B : Sphere) (i : Coord) :
    |sample A i - sample B i| ≤ ‖A - B‖ := by
  have h := (norm_le_pi_norm (encode (A-B)) i).trans (encode_norm _)
  rwa [map_sub,Pi.sub_apply,encode_apply,encode_apply,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at h

lemma readPoint_coord (hd : Describes d M e (width M e) I)
    (hv : DiskData v (coeffs M e I)) (h : Horizon.Shared.Ready c d) (hq : |q| < 1) (i : Coord) :
    Approximates (fun n => output (readPoint c d h q hq n).data i) (sample (v q) i) := by
  intro n
  have he := (sample_diff _ _ i).trans (readPoint_error hd hv h hq n)
  rwa [Point.sample_eq] at he

end Reading

end ThreeBody.Space
