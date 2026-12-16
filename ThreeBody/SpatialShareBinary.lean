module

public import ThreeBody.SpatialShareRound

/-! # Exactly which binary and decimal rounded reports are enough -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Reading
open Cut.Farey
variable {s p : ℚ} {b c x y ε : ℝ} {j n m : ℕ}

set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

lemma early :
    ∀ i : Fin 29, nearest (2^i.val) west.left=nearest (2^i.val) west.right := by
  decide +kernel

lemma previous :
    ∀ i : Fin 9, nearest (10^i.val) west.left=nearest (10^i.val) west.right := by
  decide +kernel

lemma boundary :
    nearest (2^29) west.left=223704296 ∧ nearest (2^29) west.right=223704297 ∧
    nearest (2^29) east.left=224809220 ∧ nearest (2^29) east.right=224809221 ∧
    nearest (2^30) west.left=447408593 ∧ nearest (2^30) west.right=447408593 := by
  decide +kernel

theorem binary :
    Works (nearest (2^n)) ↔ n=29 ∨ 31≤n := by
  constructor
  · intro hp
    have h := ((criterion (ordered _)).mp hp).1
    by_cases h₁ : n<29
    · exact False.elim (h.ne (early ⟨n,h₁⟩))
    have ht : n≠30 := by
      rintro rfl
      exact h.ne (boundary.2.2.2.2.1.trans boundary.2.2.2.2.2.symm)
    omega
  rintro (rfl|hn)
  · rw [criterion (ordered _)]
    exact ⟨by rw [boundary.1,boundary.2.1];decide,
      by rw [boundary.2.2.1,boundary.2.2.2.1];decide⟩
  exact fine (le_trans (by decide : 1562381055≤2^31)
    (Nat.pow_le_pow_right (by decide) hn))

theorem decimal :
    Works (nearest (10^n)) ↔ 9≤n := by
  constructor
  · intro hp
    by_contra! hn
    exact ((criterion (ordered _)).mp hp).1.ne (previous ⟨n,hn⟩)
  intro hn
  rcases hn.eq_or_lt with h|h
  · subst n
    rw [criterion (ordered _)]
    constructor <;> decide +kernel
  exact fine (le_trans (by decide : 1562381055≤10^10)
    (Nat.pow_le_pow_right (by decide) h))

end Reading
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
