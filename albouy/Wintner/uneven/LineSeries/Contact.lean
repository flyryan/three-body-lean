module

public import LineSeries.Physical

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

local notation "ps" => PowerSeries ℝ
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {X Y : Vec ℝ} {μ : Vec ℝ} {j₂ j₃ l a β δ t p w : ℝ} {P L N : Vec ps} {J : Pairs ps}
 {d : Seed ℝ} {q : Tape ℝ}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape δ t)

lemma impulse_resolved {B : FieldRow ℝ} {E : Mesh ℝ}
    (G : EqualStep.Table (fun i=>a*μ i) 0 (a*l/2) J X Y P)
    (f : Encodes d μ j₂ j₃ l a β δ t p w) (h : n≤8) (hn : 0<n)
    (r : ∀ k, k≤n → B k=rowAt P k)
    (v : ∀ k, k≤n → ∀ i j, i≠j → E k i j=coeffEdge J k i j) :
    updateBody d E B n = rowAt P (n+1) := by
  have he : tensor μ E B n=loading μ J P n := by
    rw [tensor,loading,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [r _ (Nat.sub_le n k)]
    exact act_congr (v k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [update_eq,f.mass,he,f.scale,f.gain n hn h,f.drift n hn h,r n le_rfl,Table_impulse G hn]
  simp only [div_eq_mul_inv]

namespace Encodes
variable (f : Encodes d μ j₂ j₃ l a β δ t p w) (g : Ledger μ j₂ j₃ l a β δ t p w J P L N)
include f g

lemma launch : Matches (start d) P L N J 0 := by
  constructor
  · intro c k h
    interval_cases k
    · cases c
      · exact f.body.trans g.p0.symm
      · exact g.l0.symm
      · exact g.n0.symm
    · cases c
      · exact f.first.trans g.p1.symm
      · exact f.second.trans g.l1.symm
      · exact f.body.trans g.n1.symm
  · intro k hk i j _
    rw [Nat.eq_zero_of_le_zero hk,g.base]
    exact congrFun (congrFun f.beginEdge i) j

lemma advance_match (h : Matches q P L N J n) (hn : n<8) :
    Matches (advance d n q) P L N J (n+1) := by
  have e : ∀ k, k≤n+1 → ∀ i j, i≠j → (advance d n q).edge k i j=coeffEdge J k i j := by
    intro k hk i j hij
    simp only [advance,grow]
    split
    next g₀ => exact h.2 _ g₀ _ _ hij
    next hv =>
      rw [show k=n+1 by omega]
      exact h.edges g f hn hij
  refine ⟨?_,e⟩
  intro c k hk
  change grow (q.body c) (n+1)
    (updateBody d (advance d n q).edge (q.body c) (n+1)) k=_
  unfold grow
  split
  next d₀ => exact h.1 c k d₀
  next =>
    rw [show k=n+1+1 by omega]
    cases c
    · exact impulse_resolved g.first f hn (by omega) (h.1 .long) e
    · exact impulse_resolved g.second f hn (by omega) (h.1 .side) e
    · exact impulse_resolved g.third f hn (by omega) (h.1 .top) e

lemma reaches (v : n≤8) : Matches (run d n) P L N J n := by
  induction n with
  | zero => exact f.launch g
  | succ n ih => exact f.advance_match g (ih (by omega)) v

theorem zero (v : n≤9) : output d n=0 := by
  have h := f.reaches g (n:=n-1) (by omega)
  rw [output,measure_eq,← g.vanishes n,volAt,volAt]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hk hi
  rw [h.1 _ k (by omega),h.1 _ i (by omega),h.1 _ (n-k-i) (by omega)]
  rfl

end Encodes

end LineSeries
