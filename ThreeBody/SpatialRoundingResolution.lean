module

public import ThreeBody.SpatialRoundingRepair

/-! # Once two binary precisions work, every finer one works -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {X Y : Type*} {measure : X → ℚ} {goal : X → Y}
variable {A B : ℕ → Y} {z : X}

lemma error (hq : 0≤q) (hc : 0<c) :
    |(nearest c q:ℚ)/c-q|≤1/(2*(c:ℚ)) := by
  have ht := Nat.floor_le (by positivity : 0≤(c:ℚ)*q+1/2)
  have hu := Nat.lt_floor_add_one ((c:ℚ)*q+1/2)
  unfold nearest
  generalize ⌊(c:ℚ)*q+1/2⌋₊=z at ht hu ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [ht,hu]

theorem finer (h₀ : ∀ z, 0≤measure z) (ha : Enough measure goal a)
    (hb : Enough measure goal b) (he : b=2*m*a) (hp : 0<b) (hc : 2*b≤c) :
    Enough measure goal c := by
  obtain ⟨H,hH⟩ := noisy h₀ ha hb he hp
  refine ⟨fun z => H ((z:ℚ)/c),fun z => hH z _ ?_⟩
  have ht : 2*(b:ℚ)≤c := by exact_mod_cast hc
  exact (error (h₀ z) (by omega : 0<c)).trans
    (one_div_le_one_div_of_le (by positivity) (by linarith only [ht]))

lemma refine_scale (h : i<j) : ∃ m, 2^j=2*m*2^i := by
  refine ⟨2^(j-i-1),?_⟩
  have ht : j=1+(j-i-1)+i := by omega
  conv => lhs;rhs;rw [ht]
  rw [pow_add,pow_add,pow_one]

/-- For direct rounding from the original scalar, with halves rounded up.
The target and the set of possible inputs can be arbitrary. -/
theorem persistent (h₀ : ∀ z, 0≤measure z) (hi : Enough measure goal (2^i))
    (hj : Enough measure goal (2^j)) (hij : i<j) (hjk : j≤k) :
    Enough measure goal (2^k) := by
  rcases hjk.eq_or_lt with h|h
  · rwa [←h]
  obtain ⟨m,he⟩ := refine_scale hij
  apply finer h₀ hi hj he (by positivity)
  simpa only [pow_succ',Nat.mul_comm] using
    (Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤k from h))

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
