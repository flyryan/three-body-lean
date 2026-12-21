module

public import LineLanes.Read
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace LineLanes

open Polynomial
variable {a b c h k n m p j : ℕ}

lemma Small.add {P Q : ℕ[X]} (hp : Small a P) (hq : Small b Q) : Small (a+b) (P+Q) := by
  intro i
  rw [coeff_add]
  exact Nat.add_le_add (hp i) (hq i)

lemma Small.scale {P : ℕ[X]} (m : ℕ) (hp : Small a P) : Small (m*a) (C m*P) := by
  intro i
  rw [coeff_C_mul]
  exact Nat.mul_le_mul_left m (hp i)

end LineLanes
