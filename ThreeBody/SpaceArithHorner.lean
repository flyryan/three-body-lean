module

public import ThreeBody.SpaceArithBlock
public import ThreeBody.SpaceSeriesTerm

/-! # Horner evaluation of a finite prefix without powering backend scalars -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

def Ops.zeroRow (A : Ops α) : Row α := input (fun _ => A.literal 0)

lemma Models.zeroRow (H : Models A Rel) : RelRow Rel A.zeroRow 0 := by
  apply Tracks.input_spec
  intro i
  have h : sample 0 i = 0 := by
    rcases i with ⟨i,j,k⟩|i
    · simp [sample,take]
    simp [sample]
  rw [h]
  exact H.zero

/-- For n+1 terms start with the last one. Each step needs one vector
scaling and one addition, including when the only node is zero. -/
def horner (A : Ops α) (p : ℕ → Row α) (z : α) : ℕ → ℕ → Row α
  | 0, i => p i
  | n+1, i => A.addRow (A.scaleRow z (horner A p z n (i+1))) (p i)

lemma horner_spec (H : Models A Rel) {p : ℕ → Row α} {u : ℕ → Sphere}
    {z : α} {a : ℝ} (hz : Rel z a) (n i : ℕ)
    (hu : ∀ k ≤ n, RelRow Rel (p (i+k)) (u (i+k))) :
    RelRow Rel (horner A p z n i)
      (∑ k ∈ Finset.range (n+1), a^k • u (i+k)) := by
  induction n generalizing i with
  | zero =>
    simpa [horner] using hu 0 le_rfl
  | succ n ih =>
    have hv (k : ℕ) (hk : k ≤ n) : RelRow Rel (p (i+1+k)) (u (i+1+k)) := by
      rw [show i+1+k = i+(k+1) by omega]
      exact hu _ (by omega)
    rw [horner,Finset.sum_range_succ']
    simp only [pow_zero,one_smul,Nat.add_zero]
    have he : (∑ k ∈ Finset.range (n+1), a^(k+1) • u (i+(k+1))) =
        a • ∑ k ∈ Finset.range (n+1), a^k • u (i+1+k) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_smul,pow_succ',show i+1+k = i+(k+1) by omega]
    rw [he]
    exact H.addRow (H.scaleRow hz (ih (i+1) hv)) (hu 0 (Nat.zero_le _))

def atNode (A : Ops α) (p : ℕ → Row α) (n j : ℕ) : Row α :=
  horner A p (A.literal j) n 0

lemma atNode_spec (H : Models A Rel) {p : ℕ → Row α} {u : ℕ → Sphere} {n : ℕ}
    (hu : ∀ k ≤ n, RelRow Rel (p k) (u k)) (j : ℕ) :
    RelRow Rel (atNode A p n j) (prefixValue u n j) := by
  have hv : Rel (A.literal j) (j:ℝ) := by simpa using H.literal j
  simpa only [atNode,prefixValue,zero_add] using
    horner_spec H (p := p) (u := u) hv n 0 (by simpa only [zero_add] using hu)

end Arithmetic

end ThreeBody.Space
