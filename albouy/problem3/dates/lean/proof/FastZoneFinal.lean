import FastZoneDrop
import FastZonePoly

/-! A list of observations which determines all autonomous laws also determines every law involving the common time. -/
namespace Three.FastZone
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {k n : ℕ} {c : Fin k → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {x : ℝ → Block k} {a : ℕ → Code k}

theorem detect (u : Runs m S c I x) (o : IsOpen I)
    (p : Covers S I x) (y : FastHead.Rigid m S c) (s : Silent a n I x) :
    ∀ j ≤ n, Vanishes S (a j) := by
  induction n generalizing a with
  | zero =>
    intro j k
    have h : j = 0 := by omega
    rw [h]
    apply p
    intro t w
    simpa [series] using s t w
  | succ n ih =>
    have d := leading y (a:=a) (n:=n) (ih (drop u o s) n le_rfl)
    have v₀ : Silent a n I x := by
      intro t w
      have e := d _ (u.stays t w)
      simpa only [series,Finset.sum_range_succ _ (n+1),e,zero_mul,add_zero] using s t w
    intro j k
    rcases k.eq_or_lt with rfl|l
    · exact d
    exact ih v₀ j (Nat.le_of_lt_succ l)

theorem promote (u : Runs m S c I x) (o : IsOpen I)
    (p : Covers S I x) (y : FastHead.Rigid m S c) : Full S I x := by
  intro F z t r i
  rw [evaluate]
  have b : Silent (inTime k F).coeff (inTime k F).natDegree I x := by
    intro s j
    rw [←evaluate]
    exact z s j
  refine Finset.sum_eq_zero fun l h => ?_
  rw [detect u o p y b l (Nat.le_of_lt_succ (Finset.mem_range.mp h)) r i,zero_mul]

end
end Three.FastZone
