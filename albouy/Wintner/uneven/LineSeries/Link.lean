module

public import LineSeries.Engine

@[expose] public section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

variable [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]

/-! One comparison lemma transports both evaluation homomorphisms and
arithmetic certificates. No division takes place during the run. -/

structure Link (R S : Type) [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S] where
  ok : R → S → Prop
  zero : ok 0 0
  plus : ∀ {a b c d}, ok a b → ok c d → ok (a+c) (b+d)
  minus : ∀ {a b c d}, ok a b → ok c d → ok (a-c) (b-d)
  times : ∀ {a b c d}, ok a b → ok c d → ok (a*c) (b*d)

variable (f : Link R S)
lemma Link.sumN {v : ℕ→R} {w : ℕ→S} (n : ℕ) (h : ∀ k, k<n → f.ok (v k) (w k)) :
    f.ok (sum v n) (sum w n) := by
  induction n with
  | zero => exact f.zero
  | succ n ih => exact f.plus (ih (fun i gi=>h i (by omega))) (h n (by omega))

lemma Link.four {v : Vec R} {w : Vec S} (h : ∀ i, f.ok (v i) (w i)) :
    f.ok (plus4 v) (plus4 w) :=
  f.plus (f.plus (f.plus (h 0) (h 1)) (h 2)) (h 3)

lemma Link.delta {v : Vec R} {w : Vec S} (h : ∀ i, f.ok (v i) (w i)) (i j : Label) :
    f.ok (diff v i j) (diff w i j) := f.minus (h j) (h i)

lemma Link.square {v : FieldRow R} {w : FieldRow S}
    (h : ∀ n i, f.ok (v n i) (w n i)) (i j : Label) (n : ℕ) :
    f.ok (sqRow v i j n) (sqRow w i j n) :=
  f.sumN _ fun _ _=>f.times (f.delta (h _) i j) (f.delta (h _) i j)

lemma Link.det {A B C : Vec R} {A' B' C' : Vec S} (a : ∀ i, f.ok (A i) (A' i))
    (b : ∀ i, f.ok (B i) (B' i)) (c : ∀ i, f.ok (C i) (C' i)) :
    f.ok (triple A B C) (triple A' B' C') := by
  have term (i j k : Label) := f.times (f.delta a 0 i)
    (f.minus (f.times (f.delta b 0 j) (f.delta c 0 k))
      (f.times (f.delta b 0 k) (f.delta c 0 j)))
  exact f.plus (f.plus (term 1 2 3) (term 2 3 1)) (term 3 1 2)

structure Paired (d : Seed R) (e : Seed S) (N : ℕ) : Prop where
  X : ∀ i, f.ok (d.X i) (e.X i)
  U : ∀ i, f.ok (d.U i) (e.U i)
  V : ∀ i, f.ok (d.V i) (e.V i)
  μ : ∀ i, f.ok (d.μ i) (e.μ i)
  cube : ∀ i j, f.ok (d.cube i j) (e.cube i j)
  sq : ∀ i j, i≠j → f.ok (d.sq i j) (e.sq i j)
  a : f.ok d.a e.a
  w : f.ok d.w e.w
  gain : ∀ n, n<N → f.ok (d.gain (n+1)) (e.gain (n+1))
  drift : ∀ n, n<N → f.ok (d.drift (n+1)) (e.drift (n+1))
  slope : ∀ n, n<N → ∀ k, k≤n → f.ok (d.slope n k) (e.slope n k)

structure Linked (p : Tape R) (q : Tape S) : Prop where
  row : ∀ c n i, f.ok (p.body c n i) (q.body c n i)
  mesh : ∀ n i j, f.ok (p.edge n i j) (q.edge n i j)

variable {f}
lemma Linked.measure {p : Tape R} {q : Tape S} (h : Linked f p q) (n : ℕ) :
    f.ok (LineSeries.measure p n) (LineSeries.measure q n) :=
  f.sumN _ fun _ _=>f.sumN _ fun _ _=>f.det (h.row _ _) (h.row _ _) (h.row _ _)

end LineSeries
