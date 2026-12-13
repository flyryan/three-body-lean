module

public import ThreeBody.SpatialEndpoints

/-! # Integer square roots including a zero argument -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def scaledRoot (n : ℕ) (z : ℤ) : ℤ := Nat.sqrt (z * den n).toNat

def radical (v : Name) : Name := fun n =>
  let a := v n
  span (scaledRoot n (lower a)) (scaledRoot n (upper a) + 1)

lemma sqrt_max (x : ℝ) : √(max x 0) = √x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h,Real.sqrt_eq_zero_of_nonpos h,Real.sqrt_zero]

lemma scaled_value (n : ℕ) (z : ℤ) :
    read (n+n) ((z * den n).toNat:ℤ) = max (read n z) 0 := by
  rw [Int.ofNat_toNat]
  by_cases h : 0 ≤ z
  · rw [max_eq_left (mul_nonneg h (den_pos n).le),read_mul,read_den,mul_one]
    exact (max_eq_left (mul_nonneg (Int.cast_nonneg h) (gap_pos n).le)).symm
  have hx : z * den n ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (den_pos n).le
  have hz : read n z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge h) (gap_pos n).le
  rw [max_eq_right hx,max_eq_right hz]
  simp [read]

lemma scaledRoot_spec (n : ℕ) (z : ℤ) :
    read n (scaledRoot n z) ≤ √(read n z) ∧
    √(read n z) < read n (scaledRoot n z) + gap n := by
  let b := (z * den n).toNat
  let m := scaledRoot n z
  have h : 0 ≤ read n m := mul_nonneg (Int.cast_nonneg (Int.natCast_nonneg _)) (gap_pos _).le
  have hl : m*m ≤ (b:ℤ) := by
    change (b.sqrt:ℤ)*b.sqrt ≤ (b:ℤ)
    exact_mod_cast Nat.sqrt_le b
  have hu : (b:ℤ) < (m+1)*(m+1) := by
    change (b:ℤ) < ((b.sqrt:ℤ)+1)*((b.sqrt:ℤ)+1)
    exact_mod_cast Nat.lt_succ_sqrt b
  have h₁ := read_mono (n+n) hl
  have h₂ : read (n+n) (b:ℤ) < read (n+n) ((m+1)*(m+1)) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hu) (gap_pos _)
  have hb : read (n+n) (b:ℤ) = max (read n z) 0 := scaled_value n z
  rw [hb,read_mul] at h₁
  rw [hb,read_mul,read_add,read_one] at h₂
  rw [←sqrt_max (read n z)]
  exact ⟨(Real.le_sqrt h (le_max_right _ _)).mpr (by rwa [pow_two]),
    (Real.sqrt_lt' (add_pos_of_nonneg_of_pos h (gap_pos n))).mpr (by rwa [pow_two])⟩

theorem Rep.radical {v : Name} {x : ℝ} (hv : Rep v x) :
    Rep (Enclosures.radical v) √x := by
  have hl := hv.left.sqrt.sub gap_zero
  have hu := hv.right.sqrt.add gap_zero
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply centered_span hl hu
  · intro n
    obtain ⟨a,b⟩ := scaledRoot_spec n (lower (v n))
    exact ⟨by linarith only [b],a.trans (Real.sqrt_le_sqrt (hv.holds n).left)⟩
  intro n
  rw [read_add,read_one]
  obtain ⟨a,b⟩ := scaledRoot_spec n (upper (v n))
  exact ⟨(Real.sqrt_le_sqrt (hv.holds n).right).trans b.le,add_le_add a le_rfl⟩

def Number.root (p : Number) : Number where
  data := radical p.data
  valid := by
    obtain ⟨x,hx⟩ := p.valid
    exact ⟨√x,hx.radical⟩

end ThreeBody.Space.Enclosures
