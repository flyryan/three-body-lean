import FastMeshSpace

/-! The finite portion of a short-step arithmetic progression detects the whole family. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set


variable {a b d x : ℝ}

/-- Only the part of the forward arithmetic progression in the chosen interval. -/
def grid (a b x d : ℝ) := {t ∈ Ioo a b | ∃ n : ℕ, t = x + n*d}

theorem cover (p : 0 < d) (j : x ≤ a + d) : Hits a b d (grid a b x d) := by
  intro l r u v w
  obtain ⟨n,s,t⟩ : ∃ n : ℕ, l < x + n*d ∧ x + n*d < r := by
    rcases lt_or_ge l x with h | h
    · refine ⟨0,?_⟩
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact ⟨h,by linarith⟩
    let y := (l-x)/d
    have g : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) p.le
    have c := (le_div_iff₀ p).mp (Nat.floor_le g)
    have e := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one y)
    refine ⟨⌊y⌋₊+1,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  exact ⟨_,⟨⟨u.trans s,t.trans v⟩,n,rfl⟩,s,t⟩

theorem starts (h : a < b) (p : 0 < d) : ∃ t ∈ Ioo a b, t < a + d := by
  obtain ⟨t,j,k⟩ := exists_between (lt_min h (lt_add_of_pos_right a p))
  exact ⟨t,⟨j,lt_of_lt_of_le k (min_le_left _ _)⟩,lt_of_lt_of_le k (min_le_right _ _)⟩

end
end Three.FastMesh
