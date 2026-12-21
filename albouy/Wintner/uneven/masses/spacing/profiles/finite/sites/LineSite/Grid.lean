module

public import LineSite.Regular

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


def raw (s : K31) (n k : ℕ) := mean31 (n31 s) fun i j =>
  (rel31 (shape31 s) i j)^n*(rel31 right31 i j)^k
def final31 (s : K31) (n k : ℕ) := out s (raw s n k)
def div31 (s : K31) (n : ℕ) := final31 s n 0/d31 s
def c31 (s : K31) := -div31 s 2

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {t m : ℝ} {s a : K31}

lemma Near.raw (h : Near A G) (k : Falls A t s) (i j : ℕ) :
    At4 A (G.raw t i j) (LineSite.raw s i j) :=
  h.mean (h.atN k) fun r l =>
    ((h.rel (shape_at k) r l).pow i).mul ((h.rel right_at r l).pow j)

lemma Near.atFinal (h : Near A G) (k : Falls A t s) (i j : ℕ) :
    Falls A (G.edgeOut t i j) (final31 s i j) := h.atOut k (h.raw k i j)

lemma Near.quotient (h : Near A G) (k : Falls A t s) (d : d31 s≠0) (i : ℕ) :
    Falls A (G.quotient t i) (div31 s i) := (h.atFinal k i 0).div (h.determinant k) d

def col (i : Fin 11) := (i.val:K31)+5
def row (i : Fin 6) := (i.val:K31)+1

lemma col_ne (i : Fin 11) : d31 (col i)≠0 :=
  (show ∀ i,d31 (col i)≠0 by decide +kernel) i
lemma row_ne (j : Fin 6) : row j≠0 := (show ∀ j,row j≠0 by decide +kernel) j

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
lemma site_val (i : Fin 11) : c31 (col i)=6 :=
  (show ∀ i,c31 (col i)=6 by decide +kernel) i

structure Node (A : ValuationSubring ℝ) [CharP (FieldAt A) 31] (G : Frame)
    (t m : ℝ) (s a : K31) : Prop where
  near : Near A G
  dir : Falls A t s
  size : Falls A m a
  gap : d31 s≠0
  amp : c31 s≠0
  nz : a≠0

lemma Near.node (h : Near A G) {i : Fin 11} {j : Fin 6}
    (p : Falls A t (col i)) (q : Falls A m (row j)) : Node A G t m (col i) (row j) :=
  ⟨h,p,q,col_ne i,by rw [site_val];decide,row_ne j⟩

lemma Node.scale (h : Node A G t m s a) : Falls A (G.c t) (c31 s) :=
  (h.near.quotient h.dir h.gap 2).neg

lemma Node.good (h : Node A G t m s a) : G.Good t m :=
  ⟨(h.near.determinant h.dir).nonzero h.gap,h.scale.nonzero h.amp,h.size.nonzero h.nz⟩

end

end LineSite
