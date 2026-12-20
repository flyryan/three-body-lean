import LinePoleDescent

/-! A monic equation for the complex velocity ratio and its coefficient recurrence. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


structure Recurrence (D Z : E → E) (H : E) (N : ℕ) (c : ℕ → E) : Prop where
  initial : c 0 = 1
  last : c N ≠ 0
  eq : ∀ i : ℕ, i ≤ N →
    D (c (i+1)) + ((i:E)+1) * ratio D H * c (i+1) =
      (ratio Z (c N) - (↑(N-i):E) * ratio Z H) * c i - Z (c i)

structure Simple (S : Subring E) (u H : E) : Prop where
  ne : H ≠ 0
  value : u*H ∈ S
  inv : (u*H)⁻¹ ∈ S

structure Crossing (S : Subring E) (u : E) (D Z : E → E) : Prop extends Local S u where
  dx : Law D
  dy : Law Z
  sx : Stable S D
  sy : Stable S Z
  du : D u = 1
  zu : Z u ≠ 0
  transverse : (Z u)⁻¹ ∈ S

omit [CharZero E] in
lemma Simple.sum (v : Simple S u H) (a : Local S u) (d : Law D) (s : Stable S D) :
    ratio D H + ratio D u ∈ S := by
  rw [add_comm,←product d a.ne v.ne,ratio,div_eq_mul_inv]
  exact S.mul_mem (s _ v.value) v.inv

end
end Three.LinePole
