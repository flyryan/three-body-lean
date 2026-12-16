module

public import ThreeBody.ReadingCatalogue

/-! # Constants for omitting both the time and distance of one pass -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

/-- Keep every slot except the time and distance of pass k, starting at 0. -/
def retained (k : Fin 7) : Selection :=
  Finset.univ.filter fun j => j.val ≠ 2*k.val ∧ j.val ≠ 2*k.val+1

theorem retained_cover (k : Fin 7) : Covered (retained k) (2*k.val) (2*k.val+1) := by
  intro j h
  by_contra! h'
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)

def allowance : Fin 7 → ℤ := ![1351,703,1142,1385,5610,10323,1279]

theorem omitted_test (k : Fin 7) :
    ∃ w, test readings (2*k.val) (2*k.val+1) (2^25) (allowance k) w = true := by
  fin_cases k
  · exact ⟨deck0 1,missing0⟩
  · exact ⟨deck2 3,missing1⟩
  · exact ⟨deck4 5,missing2⟩
  · exact ⟨deck6 7,missing3⟩
  · exact ⟨deck8 9,missing4⟩
  · exact ⟨deck10 11,missing5⟩
  · exact ⟨deck12 13,missing6⟩

variable {F : State → Report} {x z : State}

theorem pass_bound (h : Model readings (2^25) F) (k : Fin 7)
    (hx : x ∈ domain (1/2^25)) (hz : z ∈ domain (1/2^25)) :
    ‖x-z‖ ≤ (allowance k:ℝ) * ‖restrict (retained k) (F x) - restrict (retained k) (F z)‖ := by
  obtain ⟨w,hw⟩ := omitted_test k
  have hp : 0 < allowance k := (show ∀ i, 0 < allowance i by decide +kernel) k
  obtain ⟨c⟩ := certificate dimensions.1 dimensions.2.1 (by decide) hp hw (retained_cover k) h
  simp only [Int.cast_pow,Int.cast_ofNat] at c
  exact c.inverse hx hz

theorem six_bound (h : Model readings (2^21) F)
    (hx : x ∈ domain (1/2^21)) (hz : z ∈ domain (1/2^21)) :
    ‖x-z‖ ≤ 1743 * ‖restrict (retained 6) (F x) - restrict (retained 6) (F z)‖ := by
  obtain ⟨c⟩ := certificate dimensions.1 dimensions.2.1 (by decide) (by decide)
    firstSix (retained_cover 6) h
  simp only [Int.cast_pow,Int.cast_ofNat] at c
  exact c.inverse hx hz

end ThreeBody.Recovery.Stored
