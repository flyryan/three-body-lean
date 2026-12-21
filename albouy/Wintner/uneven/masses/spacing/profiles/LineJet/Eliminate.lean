module

public import LineJet.Third
public import LineJet.Homogeneous

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open LineSign LineSign.Pencil
variable {E : Env} {s : Data} {x : Positions} {U V : ℝ}

/-- The final algebraic step for the three exceptional shears. The input
sign tests hold on the nonsymmetric branch selected by LinePencil.ordered.
There is no division by the common multiplier of the higher coefficients. -/
theorem contradiction (h : Seeds E Pattern.level s ∨ Seeds E Pattern.half s ∨
    Seeds E Pattern.high s) (w : Law s x) (a : E 5≠0) (ω : 0≤E 11)
    (g : Values E U V) (f : 0<atPoint U V Pencil.flat)
    (b : ∀ x,0<quadratic U V x ∨ cubic U V x<0) : False := by
  rcases h with h|h|h
  · rw [g.flat_eq,flat_zero h w a,zero_mul] at f
    exact (lt_irrefl _) f
  · exact no_half h w a
  have q:=high_quadratic h w a
  rcases b (E 5*atPoint U V Pencil.r) with k|k
  · rw [g.quadratic_eq] at k
    exact k.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  rw [g.cubic_eq,high_cubic h w a,zero_mul] at k
  exact (lt_irrefl _) k

end LineJet
