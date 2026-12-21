module

public import LineAtlas.Axis

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}
variable {l : LineLanes.Equation}

lemma term_cut {i : ℕ} {w : ℤ} (f : fits d e ((i,w)::l)=true) :
    (i%16≤d ∧ i/16≤e) ∧ fits d e l=true := by
  simpa [fits] using f

section
open LineArea
variable {ι : Type} (a : Axis ι)

lemma first_bound (f : fits d e l=true) (y : ℝ) :
    Small a d (fun i=>LineGrid.eval (a.atPt i) y l) := by
  induction l with
  | nil => exact Small.const a 0 d
  | cons k l ih =>
    obtain ⟨i,w⟩:=k
    obtain ⟨⟨u,-⟩,g⟩:=term_cut f
    have r:=((Small.linear a).pow (i%16)).up (m:=d) (by simpa using u)
    refine ((r.scale ((w:ℝ)*y^(i/16))).add (ih g)).congr ?_
    intro j
    rw [LineGrid.eval]
    ring

lemma second_bound (f : fits d e l=true) (x : ℝ) :
    Small a e (fun i=>LineGrid.eval x (a.atPt i) l) := by
  induction l with
  | nil => exact Small.const a 0 e
  | cons k l ih =>
    obtain ⟨i,w⟩:=k
    obtain ⟨⟨-,u⟩,g⟩:=term_cut f
    have r:=((Small.linear a).pow (i/16)).up (m:=e) (by simpa using u)
    exact (r.scale ((w:ℝ)*x^(i%16))).add (ih g)

end

def entry (p : Pair A x) (q : Pair A y) (d e i : ℕ) :=
  mono p.a p.b d (i%16) * mono q.a q.b e (i/16)

def result (p : Pair A x) (q : Pair A y) (d e : ℕ) :=
  LineLanes.value (entry p q d e) 0

lemma evaluate (p : Pair A x) (q : Pair A y) (f : fits d e l=true) :
    Over A (p.w^d*(q.w^e*LineGrid.eval x y l)) (result p q d e l) := by
  induction l with
  | nil =>
    simpa [LineGrid.eval,result,LineLanes.value] using Over.zero (A:=A)
  | cons k l ih =>
    obtain ⟨i,w⟩:=k
    obtain ⟨⟨u,v⟩,g⟩:=term_cut f
    refine (((Over.int w).mul ((p.mono u).mul (q.mono v))).add (ih g)).congr ?_ ?_
    · rw [LineGrid.eval]
      ring
    · rw [result,LineLanes.value,Nat.add_zero,zsmul_eq_mul]
      rfl

lemma falls_eval [CharP (FieldAt A) 31] {s a : K31} (p : Falls A x s) (q : Falls A y a)
    (r : LineLanes.Equation) : Falls A (LineGrid.eval x y r) (LineGrid.eval s a r) := by
  induction r with
  | nil => exact .zero
  | cons k l ih =>
    obtain ⟨i,w⟩:=k
    have z : Falls A w w:=by unfold Falls;rw [map_intCast];exact Over.int _
    exact (((z.mul (p.pow _)).mul (q.pow _))).add ih

end

end LineAtlas
