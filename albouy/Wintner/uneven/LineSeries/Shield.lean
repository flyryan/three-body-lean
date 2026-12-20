module

public import LineSeries.Cover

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

structure Order (d : Seed R) (e : R) (T : Vec R) (flat : Prop) : Prop where
  valid : ValidSquare d.X d.sq
  preserve : Preserves d.μ d.cube d.X T
  slide : flat → T=0
  long : Tube e d.X T d.U
  side : Cover e d.X T flat .side d.V

structure Protected (d : Seed R) (e : R) (T : Vec R) (flat : Prop) (q : Tape R) : Prop where
  col : ∀ c n, Cover e d.X T flat c (q.body c n)
  edge : ∀ n, Layer e (angles d T) d.cube (q.edge n)

namespace Protected
variable (o : Order d e T flat)
include o

lemma launch : Protected d e T flat (start d) := by
  refine ⟨?_,fun _=>Layer.self ..⟩
  intro c n
  simp only [start,grow]
  split
  · cases c
    · simpa only [Cover,initial,reduceCtorEq,and_false,ite_false] using Tube.axis e d.X T
    · exact Cover.zero ..
    · exact Cover.zero ..
  · cases c
    · simpa only [Cover,speed,reduceCtorEq,and_false,ite_false] using o.long
    · exact o.side
    · simpa only [Cover,speed,reduceCtorEq,and_false,ite_false] using Tube.axis e d.X T

lemma squares (h : Protected d e T flat q) (c : Col) (n : ℕ) :
    Layer e W₀ K₀ (fun i j=>sqRow (q.body c) i j n) := by
  let Y (k : ℕ) := diff (q.body c k) * diff (q.body c (n-k))
  have s : (fun i j=>sqRow (q.body c) i j n) = ∑ k∈range (n+1),Y k := by
    funext i j
    rw [sqRow,sum_range,Finset.sum_apply,Finset.sum_apply]
    rfl
  rw [s]
  exact Layer.sum _ _ (fun k _=>(h.col c k).product (h.col c (n-k)) (o.valid.edges T))

lemma quadratic (h : Protected d e T flat q) (n : ℕ) :
    Layer e W₀ K₀ (fun i j=>metric d q.body i j n) :=
  ((squares o h .long n).add (squares o h .side n)).add
    ((squares o h .top n).scale d.w)

lemma push (h : Protected d e T flat q) (n : ℕ) :
    Layer e W₀ d.cube (updateEdge d q n) := by
  let Y (k : ℕ) : Pairs R := d.slope n k •
    ((fun i j=>metric d q.body i j (k+1)) * q.edge (n-k))
  have g : Layer e W₀ (K₀*d.cube) (∑ k∈range (n+1),Y k) :=
    Layer.sum Y _ fun k _=>((quadratic o h (k+1)).mul (h.edge (n-k))).scale _
  apply ((Layer.self e W₀ d.sq).mul g).congr
  · intro i j u
    simp only [Pi.mul_apply]
    rw [←mul_assoc,←pow_two,o.valid i j u,one_mul]
  · intro i j u
    rw [Pi.mul_apply,Pi.mul_apply,updateEdge,ite_eq_right u,sum_range,Finset.sum_apply,Finset.sum_apply]
    rfl

end Protected

end LineSeries
