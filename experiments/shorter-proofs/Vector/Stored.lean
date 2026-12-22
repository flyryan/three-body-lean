module
public import Gram

/-! # Store each quadratic product once per order -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Gram.Stored

open Program (Input)
variable {K : Type} [Field K] {p : Input K}

def products (p : Input K) (t : Series K) (n : ℕ) : Vec K :=
  let x := fun i => (t i).x
  let y := fun i => (t i).y
  (contraction p x x n, contraction p x y n, contraction p y y n)

structure Memo (p : Input K) where
  t : Series K
  q : ℕ → Vec K
  valid : q = products p t

def initial (p : Input K) : Memo p :=
  ⟨fun _ => start,products p (fun _ => start),rfl⟩

lemma past {i n : ℕ} (t : Series K) (c : Cell K) (h : i<n) :
    products p (fun j => if j=n then c else t j) i = products p t i := by
  simp only [products,contraction,sum_eq,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro j hj <;>
    have := Finset.mem_range.mp hj <;>
    simp only [ite_eq_right (show j≠n by omega),ite_eq_right (show i-j≠n by omega)]

/-- Orders below n retain their stored values. The formula for i>n makes
the invariant a function equality. These entries are never requested. -/
def insert (s : Memo p) (n : ℕ) (c : Cell K) : Memo p :=
  let t := fun i => if i=n then c else s.t i
  let now := products p t n
  ⟨t, fun i => if i<n then s.q i else if i=n then now else products p t i, by
    funext i
    split
    · rw [s.valid]; exact (past s.t c ‹i<n›).symm
    split
    · subst i; rfl
    · rfl⟩

def choose (p : Input K) (t : Series K) (q : ℕ → Vec K) (n : ℕ) :=
  if n=2 then (p.a/2) • (t 0).x else
    let x := fun i => (t i).x
    let y := fun i => (t i).y
    let H := distant p t
    let T := tilt p t
    let C := centre p t
    let B := sum (fun i => dot p (x (i+1)) (x (n-(i+1)))) (n-1)
    let A := adjust (fun j => (q j).1) (fun i => (t i).inv) n/n + H n
    let F := ((3*B+A) • x 0 +
              sum (fun i => C (i+1) • x (n-(i+1))) (n-1)) +
              (T n • y 0 + sum (fun i => T (i+1) • y (n-(i+1))) (n-1))
    let d := (n:K)*(n+1)
    d⁻¹ • F + (6*dot p (x 0) F / (d*(d-6))) • x 0

def finish (p : Input K) (t : Series K) (q : ℕ → Vec K) (n : ℕ) : Cell K :=
  let x := fun i => (t i).x
  let y := fun i => (t i).y
  let a := fun j => (q j).1
  let b := fun j => (q j).2.1
  let c := fun j => (q j).2.2
  let Q := fun i => c i + p.r*lag 4 a i
  let D := fun i => 2*lag 2 b i - p.w*lag 4 a i
  let M := fun i => (t i).mean
  let N := fun i => (t i).slope
  let L := adjust D N n
  ⟨x n, y n,
    -(3/2:K)*a n-adjust a (fun i => (t i).inv) n/(2*n),
    -(3/2:K)*Q n-(adjust Q M n+p.r*L)/(2*n),
    -(3/2:K)*D n-(adjust Q N n+adjust D M n-p.w*L)/(2*n)⟩

lemma choose_eq (s : Memo p) (n : ℕ) : choose p s.t s.q n = left p s.t n := by
  rw [s.valid]
  rfl

lemma finish_eq (s : Memo p) (n : ℕ) : finish p s.t s.q n = reciprocals p s.t n := by
  rw [s.valid]
  rfl

/-- Changing only the inverse cubes leaves all three products untouched. -/
def complete (b : Memo p) (n : ℕ) : Memo p :=
  let c := finish p b.t b.q n
  let t := fun i => if i=n then c else b.t i
  ⟨t,b.q,by
    have hx : (fun i => (t i).x) = fun i => (b.t i).x := by
      funext i; dsimp only [t]; split
      · subst i; rfl
      · rfl
    have hy : (fun i => (t i).y) = fun i => (b.t i).y := by
      funext i; dsimp only [t]; split
      · subst i; rfl
      · rfl
    rw [b.valid]
    funext i
    simp only [products,hx,hy]⟩

def next (s : Memo p) (n : ℕ) : Memo p :=
  complete (insert s n ⟨choose p s.t s.q n,right p s.t n,0,0,0⟩) n

lemma next_eq (s : Memo p) (n : ℕ) :
    (next s n).t = fun i => if i=n then step p s.t n else s.t i := by
  simp only [next,complete,choose_eq,finish_eq]
  funext i
  split
  · rfl
  · simp only [insert,ite_eq_right ‹i≠n›]

def run (p : Input K) : ℕ → Memo p
  | 0 => initial p
  | n+1 => next (run p n) (n+1)

lemma correct (p : Input K) (N : ℕ) :
    (run p N).t = batch p N := by
  induction N with
  | zero => funext i; cases i <;> rfl
  | succ n ih => rw [run,next_eq,ih,extend]

def result (s : Memo p) (n : ℕ) :=
  p.I*(s.q n).2.2 + p.Λ*lag 4 (fun i => (s.q i).1) n

theorem equal (p : Input K) (N n : ℕ) : result (run p N) n = size p N n := by
  rw [result,(run p N).valid,correct]
  rfl

end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Gram.Stored
