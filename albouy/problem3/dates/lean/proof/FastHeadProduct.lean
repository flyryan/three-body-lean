import FastHeadWitness

/-! Primality for any finite product of the real snapshot set. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {S : Set Snapshot} {f g : Phase} {b d : ℝ}

theorem region_product (H : Region m S) {n : ℕ} {A B : Code n}
    (h : Vanishes S (A * B)) : Vanishes S A ∨ Vanishes S B := by
  induction n with
  | zero =>
    have q : On S ((fun j => Fin.elim0 j) : Block 0) := fun j => Fin.elim0 j
    have j := h _ q
    rw [map_mul,mul_eq_zero] at j
    rcases j with y|y
    · left; intro r _
      rwa [Subsingleton.elim r ((fun j => Fin.elim0 j) : Block 0)]
    · right; intro r _
      rwa [Subsingleton.elim r ((fun j => Fin.elim0 j) : Block 0)]
  | succ n ih =>
    by_contra! u
    obtain ⟨z,i,p,j,w⟩ := split u.1
    obtain ⟨z',i',q,j',w'⟩ := split u.2
    have x : FastGrid.head p A * FastGrid.head q B ∈ equationsOf S := by
      rintro _ ⟨y,v,rfl⟩
      have a : Vanishes S (pin y A * pin y B) := by
        intro r c
        rw [←map_mul (pin y),pin_read]
        exact h _ (join v c)
      rw [map_mul,head_read (H.valid _ v),head_read (H.valid _ v)]
      rcases ih a with d|d
      · rw [←pin_read,d p j,zero_mul]
      · rw [←pin_read y q,d q j',mul_zero]
    rcases H.prime.mem_or_mem x with k|k
    · exact w (by rw [←head_read (H.valid _ i)]; exact k _ ⟨z,i,rfl⟩)
    · exact w' (by rw [←head_read (H.valid _ i')]; exact k _ ⟨z',i',rfl⟩)

end
end Three.FastHead
