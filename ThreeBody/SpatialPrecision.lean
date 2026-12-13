module

public import ThreeBody.SpatialNames
public import ThreeBody.SpaceSearchCasts

/-! # Reading rational values with a certified error -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def fraction (n : ℕ) (z : ℤ) : ℚ := (z:ℚ) / (den n:ℚ)

def fine (n k : ℕ) (a : Ball) : Bool := decide (a.rad * den k ≤ den n)

def scale (k j : ℕ) : ℕ := (k+32) * 2^j

lemma scale_top (k : ℕ) : Tendsto (scale k) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro j
  exact Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.le_mul_of_pos_left _ (by omega))

lemma fraction_read (n : ℕ) (z : ℤ) : (fraction n z : ℝ) = read n z := by
  have h : (den n:ℝ) ≠ 0 := (by exact_mod_cast den_pos n : (0:ℝ) < den n).ne'
  simp only [fraction,Rat.cast_div,Rat.cast_intCast,read]
  apply (div_eq_iff h).mpr
  rw [mul_assoc,mul_comm (gap n),den_gap,mul_one]

lemma fine_iff (n k : ℕ) (a : Ball) :
    fine n k a = true ↔ read n a.rad ≤ (Search.noise k:ℝ) := by
  have hd : (0:ℝ) < den k := by exact_mod_cast den_pos k
  have h : (Search.noise k : ℝ) = gap k := by simp [Search.noise,gap]
  rw [h,←mul_le_mul_iff_right₀ hd,den_gap,←read_den n,read,read]
  rw [mul_left_comm,←mul_assoc,mul_le_mul_iff_left₀ (gap_pos n)]
  simp only [fine,decide_eq_true_eq]
  norm_cast

variable {v : Name} {x : ℝ} {n k : ℕ} {a : Ball}

lemma Holds.accurate (ha : Holds n a x) (hf : fine n k a = true) :
    |x - (fraction n a.mid:ℝ)| ≤ (Search.noise k:ℝ) := by
  rw [fraction_read]
  exact le_trans ha ((fine_iff _ _ _).mp hf)

lemma Rep.eventually_fine (hv : Rep v x) (k : ℕ) :
    ∀ᶠ n in atTop, fine n k (v n) = true := by
  filter_upwards [hv.small.eventually (gt_mem_nhds (Search.noise_pos k))] with n hn
  exact (fine_iff _ _ _).mpr hn.le

def Readable (v : Name) := ∀ k, ∃ j, fine (scale k j) k (v (scale k j)) = true

theorem Rep.readable (hv : Rep v x) : Readable v :=
  fun k => ((scale_top k).eventually (hv.eventually_fine k)).exists

def approx (v : Name) (h : Readable v) (k : ℕ) : ℚ :=
  let n := scale k (Nat.find (h k))
  fraction n (v n).mid

theorem Rep.accurate (hv : Rep v x) (h : Readable v) (k : ℕ) :
    |x - (approx v h k:ℝ)| ≤ (Search.noise k:ℝ) :=
  (hv.holds _).accurate (Nat.find_spec (h k))

end ThreeBody.Space.Enclosures
