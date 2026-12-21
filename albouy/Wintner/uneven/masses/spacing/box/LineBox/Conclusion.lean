module

public import LineBox.Orders
public import LineBox.Order1234
public import LineBox.Order1243
public import LineBox.Order1324
public import LineBox.Order1342
public import LineBox.Order1423
public import LineBox.Order1432
public import LineBox.Order2134
public import LineBox.Order2143
public import LineBox.Order2314
public import LineBox.Order2413
public import LineBox.Order3124
public import LineBox.Order3214

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

theorem ready : ∀ k ∈ listed, collect k := by
  simp only [listed,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,
    and_true]
  exact ⟨@done1234,
    @done1243,
    @done1324,
    @done1342,
    @done1423,
    @done1432,
    @done2134,
    @done2143,
    @done2314,
    @done2413,
    @done3124,
    @done3214⟩

theorem near {m : Vec ℝ} (h : Near m) : LineOpen.Restriction m := by
  intro G I q v u
  simpa only [one_mul] using @conclude ready m h 1 one_ne_zero G I q v u

theorem exact_list : LineOpen.Restriction ![1,2,3,4] := by
  apply near
  intro i
  fin_cases i <;> norm_num [rank,tolerance]

theorem positive_scale {m : Vec ℝ} {s : ℝ} (hs : 0<s)
    (h : ∀ i : Label, |m i/s-((i.val:ℝ)+1)| ≤ 1/10^60) :
    LineOpen.Restriction m := by
  have h₀ : Near (fun i=>m i/s) := by
    intro i
    simpa only [rank,Nat.cast_add,Nat.cast_one,tolerance] using h i
  intro G I q v u
  simpa only [mul_div_cancel₀ _ hs.ne'] using
    @conclude ready (fun i=>m i/s) h₀ s hs.ne' G I q v u

end LineBox
