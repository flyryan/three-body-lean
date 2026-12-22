module

public import LineEven.All
public import LineEven.Box
public import LineAtlas.Shift

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open LineChart LineGuard
open LineSite (col row)
open LineAtlas (Pair direction mass dir mod_mass directions masses interpolate falls_eval
  result entry mono first_bound second_bound evaluate shifted exists_pair)
open LineGrid (shifts)
open LineLanes


open LineArea

variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}
variable {l : LineLanes.Equation}
variable [CharP (FieldAt A) 31] {G : Frame} {n : ℕ}

lemma good_at (h : Near A G) (g : G.Good x y) (i : Fin 11) : G.Good (direction i) y :=
  let k := (h.node (dir i) (mod_mass 0)).good
  ⟨k.node,k.amplitude,g.scalar⟩

lemma sample_zero (h : Near A G) (C : Certificate n l) (i : Fin 11) (j : Fin 6)
    (u : G.Good (direction i) (mass j)) :
    Over A (test u.pivot n-LineGrid.eval (direction i) (mass j) l) 0 := by
  have p:=((h.node (dir i) (mod_mass j)).volume u C.1).val (C.2.2 i j)
  exact (Over.sub p (falls_eval (dir i) (mod_mass j) l)).congr rfl (sub_self _)

lemma vertical (P : G.Paired) (h : Near A G) (C : Certificate n l) (g : G.Good x y)
    (q : Pair A y) (i : Fin 11) :
    Over A (q.w^(n-5)*(test (good_at h g i).pivot n-LineGrid.eval (direction i) y l)) 0 := by
  let T:={m // G.Good (direction i) m}
  let a : Axis T:=⟨Subtype.val,1⟩
  have u : Small a (n-5) (fun z=>test z.property.pivot n) :=
    Frame.Paired.vertical (F:=G) P a.atPt (fun z=>z.property) n
  let c : Fin 6→T:=fun j=>⟨mass j,(h.node (dir i) (mod_mass j)).good⟩
  exact interpolate (u.sub (second_bound a C.2.1 (direction i)))
    (by have:=C.1;simp;omega) c row masses mod_mass
    (fun j=>sample_zero h C i j (c j).property) ⟨y,good_at h g i⟩ q

lemma joint (P : G.Paired) (h : Near A G) (C : Certificate n l) (g : G.Good x y)
    (p : Pair A x) (q : Pair A y) (z : test g.pivot n=0) :
    result p q (2*(n-5)) (n-5) l=0 := by
  let T:={t // G.Good t y}
  let a : Axis T:=⟨Subtype.val,1⟩
  have u : Small a (2*(n-5)) (fun z=>test z.property.pivot n) :=
    Frame.Paired.horizontal (F:=G) P a.atPt (fun z=>z.property) n
  let c : Fin 11→T:=fun i=>⟨direction i,good_at h g i⟩
  have b:=interpolate ((u.sub (first_bound a C.2.1 y)).scale (q.w^(n-5)))
    (by have:=C.1;simp;omega) c col directions dir (vertical P h C g q) ⟨x,g⟩ p
  change Over A (p.w^(2*(n-5))*(q.w^(n-5)*(test g.pivot n-LineGrid.eval x y l))) 0 at b
  rw [z,zero_sub,mul_neg,mul_neg] at b
  exact (evaluate p q C.2.1).unique (by simpa only [neg_neg,neg_zero] using b.neg)

lemma columns_zero (P : G.Paired) (h : Near A G)
    (C : Certificate n l) (g : G.Good x y) (p : Pair A x) (q : Pair A y)
    (z : LineArea.test g.pivot n=0) :
    ∀ j∈shifts n, value (entry p q 15 12) j l=0 := by
  intro j b
  obtain ⟨_,s⟩:=List.mem_filter.mp b
  have r : j%16+2*(n-5)≤15 ∧ j/16+(n-5)≤12 := by simpa using s
  rw [shifted p q C.2.1 r.1 r.2,joint P h C g p q z,zero_mul]

end

end LineEven
