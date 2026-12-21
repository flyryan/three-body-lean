module

public import LinePath.Width

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

def embed (n : ℕ) : ℝ := n

structure Lin (R : Type) where
  c0 : R
  c1 : R

def Lin.atX (p : Lin ℝ) (x : ℝ) := p.c0+p.c1*x^1

structure Quad (R : Type) where
  c0 : R
  c1 : R
  c2 : R

def Quad.atX (p : Quad ℝ) (x : ℝ) := p.c0+p.c1*x^1+p.c2*x^2

structure Cub (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

def Cub.atX (p : Cub ℝ) (x : ℝ) := p.c0+p.c1*x^1+p.c2*x^2+p.c3*x^3

structure Quart (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R

def Quart.atX (p : Quart ℝ) (x : ℝ) := p.c0+p.c1*x^1+p.c2*x^2+p.c3*x^3+p.c4*x^4

def readCub {R : Type} [Zero R] [Mul R] [Sub R] [Add R] (s : ℕ→R) (F : R→R) : Cub R :=
  ⟨s 24*F (s 1)-s 36*F (s 2)+s 24*F (s 3)-s 6*F (s 4),
   0-s 26*F (s 1)+s 57*F (s 2)-s 42*F (s 3)+s 11*F (s 4),
   s 9*F (s 1)-s 24*F (s 2)+s 21*F (s 3)-s 6*F (s 4),
   0-s 1*F (s 1)+s 3*F (s 2)-s 3*F (s 3)+s 1*F (s 4)⟩

def readQuart {R : Type} [Zero R] [Mul R] [Sub R] [Add R] (s : ℕ→R) (F : R→R) : Quart R :=
  ⟨s 120*F (s 1)-s 240*F (s 2)+s 240*F (s 3)-s 120*F (s 4)+s 24*F (s 5),
   0-s 154*F (s 1)+s 428*F (s 2)-s 468*F (s 3)+s 244*F (s 4)-s 50*F (s 5),
   s 71*F (s 1)-s 236*F (s 2)+s 294*F (s 3)-s 164*F (s 4)+s 35*F (s 5),
   0-s 14*F (s 1)+s 52*F (s 2)-s 72*F (s 3)+s 44*F (s 4)-s 10*F (s 5),
   s 1*F (s 1)-s 4*F (s 2)+s 6*F (s 3)-s 4*F (s 4)+s 1*F (s 5)⟩

lemma readCub_eval {F : ℝ→ℝ} (h : OnLine 3 F) {a : ℝ} (ha : a≠0) :
    (readCub embed F).atX a=6*F a := by
  obtain ⟨p,hp,e⟩:=h
  unfold Cub.atX readCub embed
  have S (x : ℝ) (hx : x≠0) := (e x hx).trans (expansion hp x)
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [S a ha,S 1 (by norm_num),S 2 (by norm_num),S 3 (by norm_num),S 4 (by norm_num)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

lemma readQuart_eval {F : ℝ→ℝ} (h : OnLine 4 F) {a : ℝ} (ha : a≠0) :
    (readQuart embed F).atX a=24*F a := by
  obtain ⟨p,hp,e⟩:=h
  unfold Quart.atX readQuart embed
  have S (x : ℝ) (hx : x≠0) := (e x hx).trans (expansion hp x)
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [S a ha,S 1 (by norm_num),S 2 (by norm_num),S 3 (by norm_num),S 4 (by norm_num),S 5 (by norm_num)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

end LinePath
