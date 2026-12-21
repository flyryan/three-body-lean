module

public import LineDigits.Compare
public import LineDigits.Row9
public import LineDigits.Row10
public import LineDigits.Row11
public import LineDigits.Row12
public import LineDigits.Row13
public import LineDigits.Row14
public import LineDigits.Row15
public import LineDigits.Row16
public import LineDigits.Row17
public import LineDigits.Row18
public import LineDigits.Row19
public import LineDigits.Row20
public import LineDigits.Row21
public import LineDigits.Row22
public import LineDigits.Row23

@[expose] public section
namespace LineDigits
open Polynomial

open LineLanes LineLanes.Data
variable {R : Type} [Field R] [CharZero R] {x y z b a e : R}

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

lemma transfer (u : passes x y z b a e) : satisfies (obs x y z b a e) := by
  intro p m
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_zero (u 9 (by decide) (by decide)) r9_0 r9_1 r9_2 (by decide)
  · exact row_zero (u 10 (by decide) (by decide)) r10_0 r10_1 r10_2 (by decide)
  · exact row_zero (u 11 (by decide) (by decide)) r11_0 r11_1 r11_2 (by decide)
  · exact row_zero (u 12 (by decide) (by decide)) r12_0 r12_1 r12_2 (by decide)
  · exact row_zero (u 13 (by decide) (by decide)) r13_0 r13_1 r13_2 (by decide)
  · exact row_zero (u 14 (by decide) (by decide)) r14_0 r14_1 r14_2 (by decide)
  · exact row_zero (u 15 (by decide) (by decide)) r15_0 r15_1 r15_2 (by decide)
  · exact row_zero (u 16 (by decide) (by decide)) r16_0 r16_1 r16_2 (by decide)
  · exact row_zero (u 17 (by decide) (by decide)) r17_0 r17_1 r17_2 (by decide)
  · exact row_zero (u 18 (by decide) (by decide)) r18_0 r18_1 r18_2 (by decide)
  · exact row_zero (u 19 (by decide) (by decide)) r19_0 r19_1 r19_2 (by decide)
  · exact row_zero (u 20 (by decide) (by decide)) r20_0 r20_1 r20_2 (by decide)
  · exact row_zero (u 21 (by decide) (by decide)) r21_0 r21_1 r21_2 (by decide)
  · exact row_zero (u 22 (by decide) (by decide)) r22_0 r22_1 r22_2 (by decide)
  · exact row_zero (u 23 (by decide) (by decide)) r23_0 r23_1 r23_2 (by decide)

/-- Simultaneous vanishing in the translated integer recurrence forces
all three remaining amplitudes to vanish if the second parameter is nonzero. -/
theorem vanishing (hy : y ≠ 0) (u : passes x y z b a e) : b=0 ∧ a=0 ∧ e=0 :=
  rule_out hy (transfer u)

#print axioms vanishing

end LineDigits
