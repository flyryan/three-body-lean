module

public import LineRecast.Evaluate

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LinePack
open EqualStep.Pack (Site)
variable {s : Site} {K : Type} [Field K] {X : List K}

/-- A polynomial combination of three rows. The integer lists
encode only polynomial multipliers. No division by a row is used. -/
structure Proof where
  g : LinePack.Terms
  j : LinePack.Terms
  k : LinePack.Terms

def total (p : Proof) (b : Three (Cell s)) :=
  pack s p.g*b.six+pack s p.j*b.nine+pack s p.k*b.ten

def accepts (p : Proof) (b : Three (Cell s)) (r : Cell s) (n : ℕ) :=
  verify n (r-total p b)

lemma Fits.total {v : Three (Cell s)} (w : Fits X v) (p : Proof) :
    Sound X (LineRecast.total p v) 0 :=
  ((((reads s X p.g).mul w.six).add ((reads s X p.j).mul w.nine)).add
    ((reads s X p.k).mul w.ten)).congr (by simp)

lemma Fits.conclude [CharP K 67] {v : Three (Cell s)} {p : Proof} {n : ℕ} {r : Cell s}
    {z : K} (w : Fits X v) (h : Sound X r z) (g : accepts p v r n=true) : z=0 :=
  h.same (w.total p) g

def limited (p : Proof) (b : Three (Cell s)) (r : Cell s) (n : ℕ) :=
  verify n (r-(pack s p.g*b.six+pack s p.j*b.nine))

lemma Fits.close [CharP K 67] {v : Three (Cell s)} {p : Proof} {n : ℕ} {r : Cell s}
    {z : K} (w : Fits X v) (h : Sound X r z) (g : limited p v r n=true) : z=0 := by
  have y:=((reads s X p.g).mul w.six).add ((reads s X p.j).mul w.nine)
  exact h.same (y.congr (by simp)) g

def spike (t : Cell s) :=
  let x:=t*(t-scalar s 2)*(t-scalar s 4)*(t+scalar s 7)
  repeatMul (scalar s 1) x 8

lemma spike_test {t : Cell s} {u : K} (a : Sound X t u) :
    Sound X (spike t) ((u*(u-2)*(u-4)*(u+7))^8) := by
  have k (z : ℤ) : Sound X (scalar s z) (z:K) :=const s X z
  have r:=((a.mul (a.sub (k 2))).mul (a.sub (k 4))).mul (a.add (k 7))
  have q:=lift_pow (link s X) (a:=scalar s 1) (c:=(1:K)) sound_one r 8
  apply LinePack.Sound.congr q
  simp only [times_eq,Int.cast_ofNat]

lemma gen₁ (x y : K) (w : s.radix=[60]) : Sound [x,y] (atom s 1 1) x := by
  apply (unit s [x,y] _).congr
  rw [w]
  simp [tag]

lemma gen₂ (x y : K) (w : s.radix=[60]) : Sound [x,y] (atom s 60 1) y := by
  apply (unit s [x,y] _).congr
  rw [w]
  simp [tag]

lemma only_var (x : K) (w : s.radix=[]) : Sound [x] (atom s 1 1) x := by
  apply (unit s [x] _).congr
  simp [w,tag]

end

end LineRecast
