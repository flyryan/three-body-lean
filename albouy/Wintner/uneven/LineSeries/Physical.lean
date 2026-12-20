module

public import LineSeries.Algebra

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

/-- The coefficients actually used up to volume degree nine. -/
structure Encodes (d : Seed ℝ) (μ : Vec ℝ) (j₂ j₃ l a β δ t p w : ℝ) : Prop where
  body : d.X=sites j₂ j₃
  first : d.U=β • EqualStep.shape δ t
  second : d.V=p • sites j₂ j₃ + EqualStep.shape δ t
  mass : d.μ=μ
  scale : d.a=a
  norm : d.w=w
  beginEdge : d.cube=baseEdges (sites j₂ j₃)
  inv : ∀ i j, i≠j → d.sq i j= ((diff (sites j₂ j₃) i j)^2)⁻¹
  gain : ∀ n : ℕ, 0<n → n≤8 → d.gain n= (((n:ℝ)+1)*n)⁻¹
  drift : ∀ n : ℕ, 0<n → n≤8 → d.drift n=l*(1-((n:ℝ)-1)*n/2)
  slope : ∀ n : ℕ, n<8 → ∀ k, k≤n → d.slope n k=Strait.weight n k

def select (P L N : Vec ps) : Col → Vec ps
  | .long => P
  | .side => L
  | .top => N

def Matches (q : Tape ℝ) (P L N : Vec ps) (J : Pairs ps) (n : ℕ) : Prop :=
  (∀ c k, k≤n+1 → q.body c k = rowAt (select P L N c) k) ∧
  (∀ k, k≤n → ∀ i j, i≠j → q.edge k i j=coeffEdge J k i j)

lemma agrees_sq {U : Vec ps} {B : FieldRow ℝ}
    (h : ∀ k, k≤n → B k = rowAt U k) (i j : Label) :
    sqRow B i j n=cf n ((U j-U i)^2) := by
  rw [sqRow,sum_range,pow_two,Strait.convolve]
  apply sum_congr rfl
  intro k hk
  have h₁:=mem_range.mp hk
  rw [h k (by omega),h _ (Nat.sub_le n k)]
  simp only [diff,rowAt,map_sub]

lemma Matches.metric_eq (h : Matches q P L N J n) (e : d.w=w) (i j : Label)
    (g : k≤n+1) : metric d q.body i j k=cf k (EqualStep.metric w P L N i j) := by
  have v (c : Col) := agrees_sq (n:=k) (fun u hu=>h.1 c u (hu.trans g)) i j
  rw [metric,e,v,v,v,EqualStep.metric,map_add,map_add,PowerSeries.coeff_C_mul]
  rfl

lemma Matches.edges (h : Matches q P L N J n) (b : Ledger μ j₂ j₃ l a β δ t p w J P L N)
    (f : Encodes d μ j₂ j₃ l a β δ t p w) (v : n<8) (hij : i≠j) :
    updateEdge d q n i j=coeffEdge J (n+1) i j := by
  rw [updateEdge,ite_eq_right hij,f.inv i j hij,b.drive hij,sum_range,Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have k₀: k≤n:= Nat.le_of_lt_succ (mem_range.mp hk)
  rw [f.slope n v k k₀,h.metric_eq f.norm i j (Nat.succ_le_succ k₀),
    h.2 _ (Nat.sub_le n k) i j hij]
  change ((gap X₀ i j)^2)⁻¹ * _ = _
  ring

end LineSeries
