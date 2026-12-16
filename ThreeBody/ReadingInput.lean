module

public import ThreeBody.ReadingSums

/-! # The complete response rows and the restricted coordinate list -/
@[expose] public section
namespace ThreeBody.Recovery.Stored

/-- One row for one time or distance. Entries are integers in units of
2^(-224). The final four fields hold the proposed errors for the real
remainder, linear part, quadratic part and analytic tail respectively. -/
structure Source where
  constant : ℤ
  linear : Row
  quad : Row
  remainder : ℤ
  e₁ : ℤ
  e₂ : ℤ
  tail : ℤ

def DataOf (b : Source) (s : Seven.Cube.Summary) : Prop :=
  b.linear.length=22 ∧ b.quad.length=253 ∧ s.c=b.constant ∧
    s.l=mass b.linear ∧ s.q=mass b.quad ∧ s.e=b.remainder

instance (b : Source) (s : Seven.Cube.Summary) : Decidable (DataOf b s) := by
  unfold DataOf
  infer_instance

/-- Retain three position components, six velocity components and three masses. -/
def axes : List ℕ := [3,6,7,12,13,14,15,16,17,18,19,20]

/-- Order the 253 products by first coordinate, then by second, with i ≤ j. -/
def pairs (indices : List ℕ) : List (ℕ × ℕ) :=
  indices.flatMap fun i => ((indices.filter fun j => decide (i ≤ j)).map fun j => (i,j))

def locations : List ℕ :=
  (pairs axes).map fun p => (pairs (List.range 22)).idxOf p

def reduce (r : List Source) : Data where
  linear := axes.map fun i => r.map fun b => entry b.linear i 0
  quad := locations.map fun i => r.map fun b => entry b.quad i 0
  e₁ := r.map Source.e₁
  e₂ := r.map Source.e₂
  tail := r.map Source.tail

theorem dimensions_full :
    axes.length=12 ∧ (pairs (List.range 22)).length=253 ∧ locations.length=78 ∧
    locations.all (fun i => decide (i<253))=true := by decide +kernel

end ThreeBody.Recovery.Stored
