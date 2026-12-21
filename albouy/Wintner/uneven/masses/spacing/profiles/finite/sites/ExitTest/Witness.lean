module

public import ExitTest.Closure

@[expose] public section
noncomputable section
namespace ExitTest

open Set
variable {σ : Type} {D : FieldLaw σ} {s p q : Poly σ}

/-- Word of shifted derivatives, in the order applied. -/
def word (D : FieldLaw σ) (x : Poly σ) (v : List ℕ) :=
  v.foldl (fun y k => step D k y) x

lemma word_iff : Link D s p q ↔ ∃ v, word D p v=s*q := by
  constructor
  · intro h
    induction h with
    | stop e => exact ⟨[],e⟩
    | next i _ ih =>
      obtain ⟨v,h⟩:=ih
      exact ⟨i::v,h⟩
  rintro ⟨v,h⟩
  induction v generalizing p with
  | nil => exact .stop h
  | cons i v ih => exact .next i (ih h)

/-- A finite certificate involving only polynomials with rational
coefficients and finite lists of natural numbers. -/
structure Certificate (σ : Type) where
  top : ℕ
  row : Fin (top+1) → Poly σ
  op : Fin (top+1) → List ℕ
  mul : Fin (top+1) → Poly σ

namespace Certificate
variable (c : Certificate σ)

def last := ∑ i, c.mul i * c.row i

def atRow (i : ℕ) : Poly σ :=
  if h : i<c.top+1 then c.row ⟨i,h⟩ else c.last

def Valid (D : FieldLaw σ) (s p : Poly σ) :=
  c.atRow 0=p ∧
  ∀ i, word D (c.row i) (c.op i) = s*c.atRow (i.val+1)

lemma on_row (i : Fin (c.top+1)) : c.atRow i.val=c.row i := by
  simp [atRow,i.isLt]

lemma at_top : c.atRow (c.top+1)=c.last := by simp [atRow]

lemma range_iff (u : ℕ→Poly σ) (n : ℕ) :
    (u '' Iic n) = Set.range (fun i : Fin (n+1) => u i.val) := by
  ext x
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,Nat.lt_succ_iff.mpr h⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩

theorem exists_valid (r : Route D s p) : ∃ c : Certificate σ,c.Valid D s p := by
  have endrow:=r.last
  rw [range_iff] at endrow
  obtain ⟨w,h⟩:=(Submodule.mem_span_range_iff_exists_fun (Poly σ)).mp endrow
  choose v hv using fun i => word_iff.mp (r.link i)
  let c : Certificate σ := ⟨r.top,fun i => r.member i.val,fun i => v i.val,w⟩
  have b : c.last=r.member (r.top+1) := by
    simp only [smul_eq_mul] at h
    exact h
  have e (i : ℕ) (w : i≤r.top+1) : c.atRow i=r.member i := by
    rcases w.eq_or_lt with k|k
    · rw [k]
      exact c.at_top.trans b
    · exact c.on_row ⟨i,k⟩
  refine ⟨c,(e _ (Nat.zero_le _)).trans r.first,fun i => ?_⟩
  rw [e _ (Nat.succ_le_of_lt i.isLt)]
  exact hv i.val
end Certificate

end ExitTest
