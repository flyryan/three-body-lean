module

public import Shadow.Newton

@[expose] public section
noncomputable section
namespace Lane
open Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
open Outbound.Example
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {u b : Row ι ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {i j a b₁ c d o l : ι}

/-- A distinguished pair, an axial origin and an additional axial point. -/
structure Mark (ι : Type) where
  a : ι
  b : ι
  c : ι
  d : ι
  ab : a≠b
  ca : c≠a
  cb : c≠b
  da : d≠a
  db : d≠b
  dc : d≠c

lemma mark (h : 3<Fintype.card ι) (e : i≠j) :
    ∃ o : Mark ι,o.a=i ∧ o.b=j := by
  have choose (s : Finset ι) (p : s.card≤3) : ∃ i,i∉s := by
    by_contra! w
    have t := Finset.card_le_card (show Finset.univ ⊆ s from fun i _=>w i)
    rw [card_univ] at t
    exact h.not_ge (t.trans p)
  obtain ⟨c,t⟩ := choose {i,j} (by rw [card_pair e];norm_num)
  simp only [mem_insert,mem_singleton,not_or] at t
  obtain ⟨d,p⟩ := choose {c,i,j}
    (by rw [card_insert_of_notMem (by simpa using t),card_pair e])
  simp only [mem_insert,mem_singleton,not_or] at p
  exact ⟨⟨i,j,c,d,e,t.1,t.2,p.2.1,p.2.2,p.1⟩,rfl,rfl⟩

namespace Mark
variable (s : Mark ι)

def X₀ (i : ι) : ℝ :=
  if i=s.a ∨ i=s.b ∨ i=s.c then 0 else ((Fintype.equivFin ι i).val:ℝ)+1

def Y₀ (i : ι) : ℝ := if i=s.a then 1 else if i=s.b then -1 else 0

def velocity (i : ι) : V ℝ := ![s.X₀ i,s.Y₀ i,0]
def shift (i : ι) : V ℝ := ![0,0,s.Y₀ i]

def swap : Equiv.Perm ι := Equiv.swap s.a s.b

lemma above (i : ι) (a : i≠s.a) (b : i≠s.b) (c : i≠s.c) : 0<s.X₀ i := by
  simp only [X₀,a,b,c,or_self,ite_false]
  positivity

lemma examples :
    s.velocity s.a= ![0,1,0] ∧ s.velocity s.b= ![0,-1,0] ∧ s.velocity s.c=0 ∧
    s.velocity s.d= ![s.X₀ s.d,0,0] ∧ 0<s.X₀ s.d := by
  refine ⟨?_,?_,?_,?_,s.above _ s.da s.db s.dc⟩
  all_goals funext i; fin_cases i <;> simp [velocity,X₀,Y₀,s.ab.symm,s.ca,s.cb,s.da,s.db,s.dc]

end Mark

end Lane
