module

public import LineSeries.Shield

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

variable {a b e : R} {K W B Z Y : Pairs R} {X U V T : Vec R}

variable {flat : Prop}
local notation "W₀" => (angles d T)
local notation "K₀" => (diff d.X * diff d.X)

namespace Protected

variable (o : Order d e T flat)
include o

lemma update (h : Protected d e T flat q) {E : Mesh R}
    (pE : ∀ k, Layer e W₀ d.cube (E k)) (c : Col) (n : ℕ) :
    Cover e d.X T flat c (updateBody d E (q.body c) n) := by
  rw [update_eq]
  apply Cover.scale
  apply Cover.add _ ((h.col c n).scale _)
  exact Cover.sum _ _ fun k _=>
    (h.col c (n-k)).transfer (o.valid.edges T) o.preserve (pE k)

lemma extend (h : Protected d e T flat q) (n : ℕ) :
    Protected d e T flat (advance d n q) := by
  let E:= grow q.edge n (updateEdge d q n)
  have b (k : ℕ) : Layer e W₀ d.cube (E k) := by
    dsimp only [E,grow]
    split
    · exact h.edge k
    · exact push o h n
  refine ⟨?_,b⟩
  intro c k
  change Cover _ _ _ _ _ (grow (q.body c) (n+1) (updateBody d E (q.body c) (n+1)) k)
  unfold grow
  split
  · exact h.col c k
  · exact update o h b c (n+1)

theorem run_at (n : ℕ) : Protected d e T flat (run d n) := by
  induction n with
  | zero => exact launch o
  | succ n ih => exact extend o ih n

end Protected

end LineSeries
