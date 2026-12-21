module

public import LineSite.Columns

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineBasis
def shape31 (t : K31) : List4 K31 := ![0,0,1,t]
def right31 : List4 K31 := ![0,0,0,1]

def rel31 (u : List4 K31) (i j : Label) := (u j-u i)/(nodes j-nodes i)
def pull31 (m : List4 K31) (i j : Label) :=
  m j*cube i j*(nodes j-nodes i)
def mean31 (m : List4 K31) (f : Label → Label → K31) :=
  fun i => ∑ j,pull31 m i j*f i j
def mom (m u : List4 K31) (n : ℕ) :=
  mean31 m fun i j => (rel31 u i j)^n

def lead (a : List4 K31) := (a 1-a 0)/2
def low (a : List4 K31) := a 2-a 0-3*lead a
def high (a : List4 K31) := a 3-a 0-6*lead a
def out (x : K31) (a : List4 K31) := high a-x*low a

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {m u : List4 ℝ} {b v : List4 K31} {t : ℝ} {s : K31}

theorem shape_at (h : Falls A t s) : At4 A (Y t) (shape31 s) := by
  intro i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · exact .zero
  · exact .zero
  · exact .one
  exact h

theorem right_at : At4 A W right31 := by
  intro i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · exact .zero
  · exact .zero
  · exact .zero
  exact .one

theorem atLead (p : At4 A m b) : Falls A (Axes.lead m) (lead b) :=
  ((p 1).sub (p 0)).div (.nat 2) (by decide)

namespace Near
variable (h : Near A G)
include h

lemma rel (q : At4 A u v) (i j : Label) :
    Falls A (Beam.rel G.X u i j) (rel31 v i j) := by
  by_cases z : i=j
  · subst j
    simpa [Beam.rel,rel31] using (Falls.zero (A:=A))
  exact ((q j).sub (q i)).div ((h.base j).sub (h.base i)) (apart i j z)

lemma mean {f : Label → Label → ℝ} {g : Label → Label → K31}
    (p : At4 A m b) (q : ∀ i j,Falls A (f i j) (g i j)) :
    At4 A (Strait.mean m G.X f) (mean31 b g) :=
  fun i => Falls.sum Finset.univ fun j =>
    ((((p j).mul (h.radii i j)).mul ((h.base j).sub (h.base i)))).mul (q i j)

lemma measure (p : At4 A m b) (q : At4 A u v) (n : ℕ) :
    At4 A (Strait.moment m G.X u n) (mom b v n) :=
  h.mean p fun i j => (h.rel q i j).pow n

lemma atLow (p : At4 A m b) : Falls A (G.low m) (low b) :=
  ((p 2).sub (p 0)).sub (h.x.mul (atLead p))

lemma atHigh (p : At4 A m b) : Falls A (G.high m) (high b) :=
  ((p 3).sub (p 0)).sub (h.y.mul (atLead p))

lemma atOut (q : Falls A t s) (p : At4 A m b) : Falls A (G.out t m) (out s b) :=
  (h.atHigh p).sub (q.mul (h.atLow p))

end Near

end

end LineSite
