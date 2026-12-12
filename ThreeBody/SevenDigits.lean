module

public import ThreeBody.SevenData

/-! # Kernel computations on the recorded integers -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
def valid (i : Fin 7) : Prop :=
  let row := data i
  row.time.checked ∧ row.distance.checked ∧
    row.time.band (timeBin i) (timeBin i+1) ∧
    row.distance.band (gapBin i) (gapBin i+1) ∧
    row.pair = (1-i.val%2,2)

instance (i : Fin 7) : Decidable (valid i) := by
  unfold valid
  dsimp only
  infer_instance

set_option maxHeartbeats 800000 in
theorem digits (i : Fin 7) : valid i := by
  fin_cases i <;> decide +kernel

theorem bin_ranges : ∀ i, 0 ≤ timeBin i ∧ timeBin i+1 ≤ 12000 ∧
    0 ≤ gapBin i ∧ gapBin i+1 ≤ 600 := by decide +kernel

theorem bin_order : ∀ i j, i < j → timeBin i+1 ≤ timeBin j := by decide +kernel

theorem closest_bin : ∀ i, i ≠ (4 : Fin 7) → gapBin 4 + 1 ≤ gapBin i := by decide +kernel

theorem tasks :
    (∑ i : Fin 7, ((data i).time.tail.length + (data i).distance.tail.length)) = 168 := by
  have hh : ∀ i : Fin 7, (data i).time.tail.length + (data i).distance.tail.length = 24 :=
    fun i => by rw [(digits i).1.1,(digits i).2.1.1]
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

end Seven

end ThreeBody
