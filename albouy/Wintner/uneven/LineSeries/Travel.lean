module

public import LineSeries.Link

@[expose] public section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

variable [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]

variable {f : Link R S} {d : Seed R} {e : Seed S}
  {p : Tape R} {q : Tape S}

namespace Paired
variable {N : ℕ} (a : Paired f d e N)
include a

lemma launch : Linked f (start d) (start e) := by
  constructor
  · intro c k i
    simp only [start,grow]
    split
    · cases c
      · exact a.X i
      · exact f.zero
      · exact f.zero
    · cases c
      · exact a.U i
      · exact a.V i
      · exact a.X i
  · exact fun _=>a.cube

lemma step_edge (h : Linked f p q) (v : n<N) (i j : Label) :
    f.ok (updateEdge d p n i j) (updateEdge e q n i j) := by
  unfold updateEdge
  split
  · exact f.zero
  next ne =>
    apply f.times (a.sq i j ne)
    apply f.sumN
    intro k hk
    apply f.times (a.slope n v k (by omega))
    apply f.times _ (h.mesh _ _ _)
    exact f.plus (f.plus (f.square (h.row _) i j _) (f.square (h.row _) i j _))
      (f.times a.w (f.square (h.row _) i j _))

lemma force {E : Mesh R} {E' : Mesh S} {b : FieldRow R} {b' : FieldRow S}
    (h : ∀ k i j, f.ok (E k i j) (E' k i j)) (g : ∀ n i, f.ok (b n i) (b' n i))
    (n : ℕ) (i : Label) :
    f.ok (pull d.μ E b n i) (pull e.μ E' b' n i) := by
  apply f.four
  intro j
  split
  · exact f.zero
  · exact f.times (a.μ j) (f.sumN _ fun _ _=>f.times (h _ _ _) (f.delta (g _) i j))

lemma step (h : Linked f p q) (v : n<N) : Linked f (advance d n p) (advance e n q) := by
  have b : ∀ k i j, f.ok ((advance d n p).edge k i j) ((advance e n q).edge k i j) := by
    intro k i j
    simp only [advance,grow]
    split
    · exact h.mesh _ i j
    · exact a.step_edge h v i j
  refine ⟨?_,b⟩
  intro c k i
  change f.ok (grow (p.body c) (n+1) (updateBody d (advance d n p).edge
    (p.body c) (n+1)) k i) (grow (q.body c) (n+1) (updateBody e (advance e n q).edge
    (q.body c) (n+1)) k i)
  unfold grow
  split
  · exact h.row c _ i
  · exact f.times (f.times a.a (a.gain _ v))
      (f.plus (f.minus (a.force b (h.row c) _ i) (a.force b (h.row c) _ 0))
        (f.times (a.drift _ v) (h.row c _ i)))

lemma execute (v : n≤N) : Linked f (run d n) (run e n) := by
  induction n with
  | zero => exact a.launch
  | succ n ih => exact a.step (ih (by omega)) v

lemma row (v : n-1≤N) : f.ok (output d n) (output e n) :=
  (a.execute v).measure n

end Paired

end LineSeries
