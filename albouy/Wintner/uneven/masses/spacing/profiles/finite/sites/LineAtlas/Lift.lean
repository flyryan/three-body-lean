module

public import LineAtlas.Newton
public import LineAtlas.Terms

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


open LineArea

variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}
variable {l : LineLanes.Equation}
variable [CharP (FieldAt A) 31] {G : Frame} {n : ℕ}

def direction (i : Fin 11) := (i.val:ℝ)+5
def mass (j : Fin 6) := (j.val:ℝ)+1

lemma dir (i : Fin 11) : Falls A (direction i) (col i) :=
  (Falls.nat i.val).add (.nat 5)
lemma mod_mass (j : Fin 6) : Falls A (mass j) (row j) :=
  (Falls.nat j.val).add .one

lemma directions : Function.Injective col := fun i j=>
  (show ∀ i j,col i=col j → i=j by decide +kernel) i j
lemma masses : Function.Injective row := fun i j=>
  (show ∀ i j,row i=row j → i=j by decide +kernel) i j

lemma interpolate {ι γ : Type} [DecidableEq γ] [Fintype γ] {z : Axis ι}
    {g : ι→ℝ} (u : Small z d g) (size : d<Fintype.card γ)
    (c : γ→ι) (z₀ : γ→K31) (j : Function.Injective z₀)
    (v : ∀ i,Falls A (z.atPt (c i)) (z₀ i)) (s : ∀ i,Over A (g (c i)) 0)
    (y : ι) (p : Pair A (z.atPt y)) : Over A (p.w^d*g y) 0 := by
  obtain ⟨f,h,w⟩:=u
  rw [←w]
  refine vanish_on (s:=Finset.univ) (t:=fun i=>z.atPt (c i)) p f h
    (by simpa using size) v ((inject31 (FieldAt A)).injective.comp j) ?_
  intro i _
  rw [w]
  exact s i

lemma good_at (h : Near A G) (g : G.Good x y) (i : Fin 11) : G.Good (direction i) y :=
  let k := (h.node (dir i) (mod_mass 0)).good
  ⟨k.node,k.amplitude,g.scalar⟩

lemma sample_zero (h : Near A G) (C : Certificate n l) (i : Fin 11) (j : Fin 6)
    (u : G.Good (direction i) (mass j)) :
    Over A (test u.axes n-LineGrid.eval (direction i) (mass j) l) 0 := by
  have p:=((h.node (dir i) (mod_mass j)).volume u C.1).val (C.2.2 i j)
  exact (Over.sub p (falls_eval (dir i) (mod_mass j) l)).congr rfl (sub_self _)

lemma vertical (h : Near A G) (C : Certificate n l) (g : G.Good x y)
    (q : Pair A y) (i : Fin 11) :
    Over A (q.w^(n-5)*(test (good_at h g i).axes n-LineGrid.eval (direction i) y l)) 0 := by
  let T:={m // G.Good (direction i) m}
  let a : Axis T:=⟨Subtype.val,1⟩
  have u : Small a (n-5) (fun z=>test z.property.axes n) :=
    Frame.vertical (F:=G) a.atPt (fun z=>z.property) n
  let c : Fin 6→T:=fun j=>⟨mass j,(h.node (dir i) (mod_mass j)).good⟩
  exact interpolate (u.sub (second_bound a C.2.1 (direction i)))
    (by have:=C.1;simp;omega) c row masses mod_mass
    (fun j=>sample_zero h C i j (c j).property) ⟨y,good_at h g i⟩ q

lemma joint (h : Near A G) (C : Certificate n l) (g : G.Good x y)
    (p : Pair A x) (q : Pair A y) (z : test g.axes n=0) :
    result p q (2*(n-5)) (n-5) l=0 := by
  let T:={t // G.Good t y}
  let a : Axis T:=⟨Subtype.val,1⟩
  have u : Small a (2*(n-5)) (fun z=>test z.property.axes n) :=
    Frame.horizontal (F:=G) a.atPt (fun z=>z.property) n
  let c : Fin 11→T:=fun i=>⟨direction i,good_at h g i⟩
  have b:=interpolate ((u.sub (first_bound a C.2.1 y)).scale (q.w^(n-5)))
    (by have:=C.1;simp;omega) c col directions dir (vertical h C g q) ⟨x,g⟩ p
  change Over A (p.w^(2*(n-5))*(q.w^(n-5)*(test g.axes n-LineGrid.eval x y l))) 0 at b
  rw [z,zero_sub,mul_neg,mul_neg] at b
  exact (evaluate p q C.2.1).unique (by simpa only [neg_neg,neg_zero] using b.neg)

end

end LineAtlas
