module

public import EqualStep.VolumeRow
public import EqualStep.Start

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four Tilt
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {s : Site} {X : List ℝ} {x y z : Wire} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}
  {n m k : ℕ} {i j : Label} {f g : Jet} {b c : ps} {q : Rows}

def Agrees (s : Site) (X : List ℝ) (n : ℕ) (f : Jet) (b : ps) :=
  ∀ i ≤ n, Sound s X (f i) (cf i b)

def Column (s : Site) (X : List ℝ) (n : ℕ) (x : Field) (P : Label→ps) :=
  ∀ i, Agrees s X n (x i) (P i)

structure MatrixAt (s : Site) (X : List ℝ) (n : ℕ) (q : Rows)
    (P L N : Label→ps) : Prop where
  fst : Column s X n q.x P
  snd : Column s X n q.y L
  thd : Column s X n q.z N

structure Given (s : Site) (X : List ℝ) (d : Data) (r a β δ t p w : ℝ) : Prop where
  right : Sound s X d.right (a*r)
  mass : Sound s X d.mass a
  shear : Sound s X d.shear β
  delta : Sound s X d.delta δ
  tip : Sound s X d.tip t
  pitch : Sound s X d.pitch p
  norm : Sound s X d.norm w

lemma Agrees.lower (a : Agrees s X n f b) (h : m ≤ n) : Agrees s X m f b :=
  fun i k => a i (k.trans h)

lemma Agrees.more (a : Agrees s X n f b) (h : Sound s X x (cf (n+1) b)) :
    Agrees s X (n+1) (advance f n x) b := by
  intro i d
  by_cases hi : i ≤ n
  · simpa [advance,hi] using a i hi
  have eq : i=n+1 := by omega
  subst i
  simpa [advance] using h

lemma Agrees.difference (a : Agrees s X n f b) (h : Agrees s X n g c) :
    Agrees s X n (Pack.difference f g) (b-c) := by
  intro i hi
  rw [map_sub]
  exact (a _ hi).diff (h _ hi)

lemma Agrees.product (a : Agrees s X n f b) (h : Agrees s X n g c) :
    Agrees s X n (Pack.product s f g) (b*c) := by
  intro i hi
  rw [Strait.convolve]
  exact Sound.sum _ fun j hj =>
    (a j ((Nat.le_of_lt_succ hj).trans hi)).multiply (h _ ((Nat.sub_le _ _).trans hi))

lemma Column.square {x : Field} (a : Column s X n x P) (i j : Label) :
    Agrees s X n (Pack.square s x i j) ((P j-P i)^2) := by
  rw [sq]
  exact ((a j).difference (a i)).product ((a j).difference (a i))

lemma width_eq (j i : Label) : (width j i:ℝ)=|idx j-idx i| := by
  simp [width,idx]

lemma idx_ne (h : i≠j) : idx j-idx i≠0 := by
  unfold idx
  exact sub_ne_zero.mpr (fun x => h (Fin.ext (by exact_mod_cast x.symm)))

end EqualStep.Pack
