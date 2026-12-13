module

public import ThreeBody.SpaceArithField
public import ThreeBody.SpaceArithHorner
public import ThreeBody.SpaceWeight

/-! # Coefficient extraction with one shared rational weight table -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

/-- A left fold of the materialized states. -/
def sumRows (A : Ops α) (p : ℕ → Row α) (n : ℕ) : Row α :=
  n.fold (fun j _ acc => A.addRow acc (p j)) A.zeroRow

lemma sumRows_spec (H : Models A Rel) {p : ℕ → Row α} {u : ℕ → Sphere}
    (n : ℕ) (hu : ∀ j < n, RelRow Rel (p j) (u j)) :
    RelRow Rel (sumRows A p n) (∑ j ∈ Finset.range n, u j) := by
  induction n with
  | zero => simpa [sumRows] using H.zeroRow
  | succ n ih =>
    rw [sumRows,Nat.fold_succ,Finset.sum_range_succ]
    exact H.addRow (ih (fun j hj => hu j (by omega))) (hu n (by omega))

/-- The node evaluation uses a Horner pass over the stored rows. Each
field contribution is scaled by the corresponding interpolation weight. -/
def extract (A : Ops α) (P : Params α) (p : ℕ → Row α) (n : ℕ) : Row α :=
  let weights := Samples.weightTable n
  sumRows A (fun j =>
    A.scaleRow (A.literal (weights.getD j 0)) (vectorField A P (atNode A p n j))) (10*n+1)

theorem extract_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    {p : ℕ → Row α} {u : ℕ → Sphere} {n : ℕ}
    (hu : ∀ k ≤ n, RelRow Rel (p k) (u k)) :
    RelRow Rel (extract A P p n) (sampleField M e u n) := by
  unfold extract sampleField nodes
  apply sumRows_spec H
  intro j hj
  rw [Samples.weightTable_eq n j hj]
  exact H.scaleRow (H.literal _) (vectorField_spec H hp (atNode_spec H hu j))

/-- In particular the lag term is zero at both n=0 and n=1. -/
def nextRow (A : Ops α) (P : Params α) (p : ℕ → Row α) (n : ℕ) : Row α :=
  let lag := A.scaleRow (A.literal (n-1:ℕ)) (p (n-1))
  let rhs := A.addRow lag (A.scaleRow P.delta (extract A P p n))
  A.scaleRow (A.literal ((n:ℚ)+1)⁻¹) rhs

theorem nextRow_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    {p : ℕ → Row α} {n : ℕ}
    (hu : ∀ k ≤ n, RelRow Rel (p k) (seriesTerm M e δ x k)) :
    RelRow Rel (nextRow A P p n) (seriesTerm M e δ x (n+1)) := by
  have h₁ : Rel (A.literal (n-1:ℕ)) ((n-1:ℕ):ℝ) := by simpa using H.literal (n-1:ℕ)
  have h₂ : Rel (A.literal ((n:ℚ)+1)⁻¹) ((n:ℝ)+1)⁻¹ := by
    simpa using H.literal ((n:ℚ)+1)⁻¹
  have h := H.scaleRow h₂ (H.addRow (H.scaleRow h₁ (hu _ (Nat.sub_le n 1)))
    (H.scaleRow hp.delta (extract_spec H hp hu)))
  rw [← seriesTerm_rec,inv_smul_smul₀ (by positivity)] at h
  exact h

end Arithmetic

end ThreeBody.Space
