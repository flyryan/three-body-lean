module

public import LineBox.Chart

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

def tolerance : ℝ := 1/10^60
def massBall (n : ℕ) := window (unit*(n:ℤ)) (2^57)

lemma contains {n : ℕ} {x : ℝ} (e : |x-(n:ℝ)| ≤ tolerance) : Covers (massBall n) x := by
  apply from_error
  have u : value (unit*(n:ℤ))=(n:ℝ) := by
    unfold value
    rw [Int.cast_mul,Int.cast_natCast]
    exact mul_div_cancel_left₀ _ kpos.ne'
  rw [u]
  apply e.trans
  unfold value tolerance K unit
  norm_num

def Chosen (k : Vec ℕ) :=
  ∀ {m : Vec ℝ}, (∀ i,0<m i) → (∀ i, |m i-(k i:ℝ)| ≤ tolerance) → Checked m

structure Data where
  labels : Vec ℕ
  sites : Vec ℤ
  error : ℕ
  tilt : Fin 2→ℤ
  flat : Fin 3→ℤ

namespace Data
def inputs (d : Data) : Vec Ball := fun i=>massBall (d.labels i)
def scheme (d : Data) : Diagram := locate d.inputs d.sites d.error

def short (d : Data) :=
  d.scheme.ends && decide (d.sites 0<d.sites 1 ∧ d.sites 1<d.sites 2 ∧
    d.sites 2<d.sites 3 ∧ d.tilt 0+2^70<d.tilt 1-2^70 ∧
    d.flat 0+2^77<d.flat 1-2^77 ∧ d.flat 1+2^77<d.flat 2-2^77) &&
    within (attempt d.inputs d.sites 0) d.error &&
    within (attempt d.inputs d.sites 1) d.error &&
    within (attempt d.inputs d.sites 2) d.error &&
    within (attempt d.inputs d.sites 3) d.error

def testH (d : Data) (i : Fin 2) :=
  testAt d.scheme.P d.scheme.half (d.tilt i) (2^70)
def testZ (d : Data) (i : Fin 3) :=
  testAt d.scheme.G d.scheme.flat (d.flat i) (2^77)
end Data

theorem certify {d : Data} (small : d.short=true)
    (a : d.testH 0=true) (b : d.testH 1=true)
    (c : d.testZ 0=true) (e : d.testZ 1=true) (f : d.testZ 2=true) :
    Chosen d.labels := by
  simp only [Data.short,Bool.and_eq_true,decide_eq_true_eq] at small
  obtain ⟨⟨⟨⟨⟨en,u,v,w,i,j,k⟩,x0⟩,x1⟩,x2⟩,x3⟩:=small
  have sm : StrictMono d.sites := by
    rw [Fin.strictMono_iff_lt_succ]
    intro o
    fin_cases o
    · exact u
    · exact v
    · exact w
  have ez : ∀ i, within (attempt d.inputs d.sites i) d.error=true := by
    intro m
    fin_cases m
    · exact x0
    · exact x1
    · exact x2
    · exact x3
  have ok : Passes d.scheme (2^70) (2^77) d.tilt d.flat := by
    refine ⟨en,?_,?_,?_,?_⟩
    · intro p q pq
      fin_cases p <;> fin_cases q <;> first | exact i | exact False.elim (by revert pq;decide)
    · intro p q pq
      have ik : d.flat 0+2^77<d.flat 2-2^77 := by omega
      fin_cases p <;> fin_cases q <;> first | exact j | exact k | exact ik |
        exact False.elim (by revert pq;decide)
    · intro p
      fin_cases p
      · exact a
      · exact b
    · intro p
      fin_cases p
      · exact c
      · exact e
      · exact f
  intro m pos near
  exact certified (fun i=>contains (near i)) pos sm ez ok

end LineBox
