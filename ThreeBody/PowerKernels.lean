module

public import ThreeBody.PowerPrimitive

/-! # Primitive recurrence for all nonnegative integer powers of the gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

/-- A speed integral that computes a gap moment of order n in exact
Kepler fall. For n = 0 this is the elapsed time. -/
structure Kernel (n : ℕ) where
  F : ℝ → ℝ
  mass : ℝ
  zero : F 0 = 0
  derivative : ∀ w, HasDerivAt F (1 / (1 + w^2)^(n+2)) w
  limit : Tendsto F atTop (𝓝 mass)

lemma piece_deriv (n : ℕ) (w : ℝ) :
    HasDerivAt (piece (n+1)) ((1 - (2*(n:ℝ)+1)*w^2)/(1+w^2)^(n+2)) w := by
  have hw : 0 < 1 + w^2 := by positivity
  have hid := hasDerivAt_id' w
  have hh := (hid.pow 2).const_add 1
  have he := hid.div (hh.pow (n+1)) (show (1+w^2)^(n+1) ≠ 0 from (pow_pos hw _).ne')
  convert! he using 1
  norm_num
  rw [pow_succ (1+w^2) (n+1),pow_succ (1+w^2) n]
  field_simp
  ring

def elapsed : Kernel 0 where
  F w := (piece 1 w + arctan w) / 2
  mass := π / 4
  zero := by simp [piece]
  derivative w := by
    have hd := ((piece_deriv 0 w).add (hasDerivAt_arctan w)).div_const 2
    have hw : 0 < 1 + w^2 := by positivity
    convert! hd using 1
    norm_num
    field_simp
    ring
  limit := by
    have ha := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
    have h := ((piece_limit 1 (by decide)).add ha).div_const 2
    convert! h using 2
    ring

/-- The standard reduction formula for inverse powers of 1+w². -/
def Kernel.step {n : ℕ} (K : Kernel n) : Kernel (n+1) where
  F w := (piece (n+2) w + (2*(n:ℝ)+3) * K.F w) / (2*(n:ℝ)+4)
  mass := (2*(n:ℝ)+3) * K.mass / (2*(n:ℝ)+4)
  zero := by simp [piece,K.zero]
  derivative w := by
    have hd := ((piece_deriv (n+1) w).add
      ((K.derivative w).const_mul (2*(n:ℝ)+3))).div_const (2*(n:ℝ)+4)
    have hw : 0 < 1 + w^2 := by positivity
    convert! hd using 1
    push_cast
    rw [pow_succ (1+w^2) (n+2)]
    field_simp
    ring
  limit := by
    have h := ((piece_limit (n+2) (by omega)).add
      (K.limit.const_mul (2*(n:ℝ)+3))).div_const (2*(n:ℝ)+4)
    rw [zero_add] at h
    exact h

def first : Kernel 1 := elapsed.step
def second : Kernel 2 := ⟨primitive, 5*π/32, primitive_zero, primitive_deriv, primitive_limit⟩
def third : Kernel 3 := second.step

lemma first_mass : first.mass = 3*π/16 := by
  simp only [first,Kernel.step,elapsed,Nat.cast_zero]
  ring

lemma third_mass : third.mass = 35*π/256 := by
  norm_num [third,Kernel.step,second]
  ring

end ThreeBody.Release.Power
