module

public import ThreeBody.ClockResidues

/-! # Complete arithmetic count for the 36-observation schedule -/
@[expose] public section
namespace ThreeBody.Probes

def centers : Finset ℕ := {1716,4005,4291,6930,8295,9010,10011,12376,13300}

theorem nine : centers.card = 9 ∧ ∀ k ∈ centers, k < 15015 := by decide

instance (z : digits) : Decidable (satisfies z) := by
  rcases z with ⟨a,b,c,d,e⟩
  unfold satisfies
  infer_instance

lemma bit {a : ℕ} (h : a < 2) : a = 0 ∨ a = 1 := by omega

set_option maxHeartbeats 1000000 in
theorem solutions (z : digits) : satisfies z ↔ z ∈ centers.image read := by
  constructor
  · rcases z with ⟨a,b,c,d,e⟩
    intro h
    have hh := h
    obtain ⟨ha,hb,hc,hd,he,_⟩ := hh
    rcases bit ha with rfl|rfl <;> rcases bit hb with rfl|rfl <;>
      rcases bit hc with rfl|rfl <;> rcases bit hd with rfl|rfl <;>
      rcases bit he with rfl|rfl <;> revert h <;> decide
  intro hz
  exact (show ∀ x ∈ centers.image read, satisfies x by decide) z hz

theorem satisfying_count : (centers.image read).card = 9 := by decide

theorem survives (k : ℕ) (hk : k < 15015) :
    avoids forbidden k ↔ k ∈ centers := by
  rw [decode,solutions,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    have he := (read_eq j k).mp h
    rw [Nat.mod_eq_of_lt (nine.2 j hj),Nat.mod_eq_of_lt hk] at he
    exact he ▸ hj
  exact fun h => ⟨_,h,rfl⟩

/-- The proof works by congruences and the 32 bit patterns. There is no
enumeration of the 15,015 candidate times in this theorem. -/
theorem all_centers :
    {k : ℕ | k < 15015 ∧ avoids forbidden k} = (centers : Set ℕ) := by
  ext k
  exact ⟨fun h => (survives k h.1).mp h.2,
    fun h => ⟨nine.2 k h,(survives k (nine.2 k h)).mpr h⟩⟩

end ThreeBody.Probes
