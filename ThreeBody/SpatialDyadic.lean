module

public import ThreeBody.SpaceArithData

/-! # Integer intervals at a chosen binary precision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

/-- Divide both entries by 2^n to read the midpoint and the error bound.
The same n applies to every scalar in a calculation. -/
structure Ball where
  mid : ℤ
  rad : ℤ
  deriving Repr, DecidableEq

abbrev Name := ℕ → Ball

def den (n : ℕ) : ℤ := 2^n

noncomputable def gap (n : ℕ) : ℝ := (1/2:ℝ)^n

noncomputable def read (n : ℕ) (z : ℤ) : ℝ := z * gap n

def Holds (n : ℕ) (a : Ball) (x : ℝ) := |x - read n a.mid| ≤ read n a.rad

structure Rep (v : Name) (x : ℝ) : Prop where
  holds : ∀ n, Holds n (v n) x
  small : Tendsto (fun n => read n (v n).rad) atTop (𝓝 0)

lemma den_pos (n : ℕ) : 0 < den n := by unfold den; positivity

lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

lemma gap_zero : Tendsto gap atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma den_gap (n : ℕ) : (den n : ℝ) * gap n = 1 := by
  simp only [den,gap,Int.cast_pow,Int.cast_ofNat,←mul_pow]
  norm_num

lemma read_add (n : ℕ) (x y : ℤ) : read n (x+y) = read n x + read n y := by
  simp [read,add_mul]

lemma read_sub (n : ℕ) (x y : ℤ) : read n (x-y) = read n x - read n y := by
  simp [read,sub_mul]

lemma read_mul (m n : ℕ) (x y : ℤ) : read (m+n) (x*y) = read m x * read n y := by
  simp only [read,gap,Int.cast_mul,pow_add]
  ring

lemma read_abs (n : ℕ) (x : ℤ) : read n |x| = |read n x| := by
  simp [read,abs_mul,abs_of_pos (gap_pos n)]

lemma read_mono {a b : ℤ} (n : ℕ) (h : a ≤ b) : read n a ≤ read n b := by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (gap_pos n).le

lemma read_den (n : ℕ) : read n (den n) = 1 := den_gap n

lemma read_one (n : ℕ) : read n 1 = gap n := by simp [read]

lemma read_div (m n : ℕ) (x : ℤ) :
    read n (x/den m) ≤ read (n+m) x ∧
    read (n+m) x < read n (x/den m) + gap n := by
  have h := read_mono (n+m) (Int.ediv_mul_le x (den_pos m).ne')
  rw [read_mul,read_den,mul_one] at h
  have k := Int.lt_ediv_add_one_mul_self x (den_pos m)
  have u : read (n+m) x < read (n+m) ((x/den m+1)*den m) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast k) (gap_pos _)
  rw [read_mul,read_den,mul_one,read_add,read_one] at u
  exact ⟨h,u⟩

lemma Holds.nonneg {a : Ball} {x : ℝ} {n : ℕ} (h : Holds n a x) :
    0 ≤ read n a.rad := (abs_nonneg _).trans h

lemma Rep.center {v : Name} {x : ℝ} (h : Rep v x) :
    Tendsto (fun n => read n (v n).mid) atTop (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ h.small)
  intro n
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact h.holds n

end ThreeBody.Space.Enclosures
