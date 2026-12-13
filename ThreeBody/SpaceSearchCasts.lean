module

public import ThreeBody.SpaceSearch

/-! # Read a rational test as inequalities in the real sphere coordinates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

lemma noise_pos (k : ℕ) : 0 < (noise k:ℝ) := by
  simp only [noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  positivity

lemma cast_q (b : Box) : (b.q:ℝ) = edgeBound b.l b.r := by
  simp [Box.q,edgeBound]

lemma cast_mid (b : Box) : (b.mid:ℝ) = midArg b.l b.r := by
  simp [Box.mid,midArg]

lemma cast_tail (b : Box) : (b.tail:ℝ) = seriesRemainder (edgeBound b.l b.r) b.N := by
  simp [Box.tail,cast_q,seriesRemainder]

lemma cast_extra (b : Box) : (b.extra:ℝ) = 2 * b.N * (noise b.k:ℝ) := by
  simp [Box.extra]

lemma cast_radius (b : Box) :
    (b.radius:ℝ) = stateRadius b.l b.r b.N + (b.extra:ℝ) := by
  simp only [Box.radius,stateRadius,stateVariation,Rat.cast_add,Rat.cast_div,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow,cast_tail,cast_q]
  ring

lemma cast_margin (o : Oracle) (b : Box) :
    (margin o b:ℝ) = (1+|(o.time b.k:ℝ)|)*((b.tail:ℝ)+b.extra)+(noise b.k:ℝ) := by
  simp [margin]

lemma lift_sample (x : Vector) (i : Coord) : sample (lift x) i = (x i:ℝ) := by
  rw [lift,sample_decode]
  simp

lemma lift_entry (x : Vector) (i : Coord) : encode (lift x) i = (x i:ℂ) := by
  rw [encode_apply,lift_sample,Complex.ofReal_ratCast]

lemma lift_time (x : Vector) : (lift x).2.1 = (x (.inr 0):ℝ) := by
  simpa [sample] using lift_sample x (.inr 0)

lemma lift_height (x : Vector) : (lift x).2.2 = (x (.inr 1):ℝ) := by
  simpa [sample] using lift_sample x (.inr 1)

lemma lift_value (o : Oracle) (b : Box) (z : ℚ) :
    lift (value o b z) = partialState (fun m => lift (o.coeff b.k m)) z b.N := by
  apply encode_injective
  funext i
  rw [lift_entry]
  simp only [value,partialState,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,lift_entry,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_ratCast,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]

lemma cast_residual (o : Oracle) (b : Box) (z : ℚ) :
    (residual o b z : ℝ) = timeResidual (o.time b.k) (lift (value o b z)) := by
  simp [residual,timeResidual,lift_time,lift_height]

lemma cast_high (o : Oracle) (b : Box) :
    (high o b:ℝ) = (lift (midVector o b)).2.2 := (lift_height _).symm

lemma check_real (o : Oracle) (ε : ℚ) (b : Box) :
    check o ε b = true ↔ b.l < b.r ∧ edgeBound b.l b.r < 1 ∧
      (residual o b b.l:ℝ) + (margin o b:ℝ) < 0 ∧
      (margin o b:ℝ) < (residual o b b.r:ℝ) ∧ (b.radius:ℝ) < 1 ∧
      2*(b.radius:ℝ) < (high o b:ℝ) ∧
      32*(b.radius:ℝ) + 8*(noise b.k:ℝ)*(high o b:ℝ) < (ε:ℝ) * (high o b:ℝ)^3 := by
  rw [check_iff,← cast_q]
  norm_cast

end Search

end ThreeBody.Space
