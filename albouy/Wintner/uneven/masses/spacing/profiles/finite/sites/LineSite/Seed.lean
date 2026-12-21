module

public import LineSite.Read
public import LineSeries.Travel

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineBasis LineArea

/-- Unrestricted Newton recurrence in the original three spatial coordinates.
The second column is twice its value in the projected recurrence. -/
def init {R : Type} [Field R] (X T μ : List4 R) (K : Pairs R) (l p w : R) :
    LineSeries.Seed R where
  X := X
  U := T
  V i := 2*(p*X i+T i)
  μ := μ
  cube := K
  sq i j := ((X j-X i)^2)⁻¹
  a := 1
  w := w
  gain n := ((n:R)*((n:R)+1))⁻¹
  drift n := (1-(n:R)*((n:R)-1)/2)*l
  slope n k := -(3*((k:R)+1)+2*((n-k:ℕ):R))/(2*(n+1:R))

def system (D : Axes) := init D.X D.T D.mass (baseEdges D.X) D.rate (pitch D) (last D)

def seed (s a : K31) := init nodes (fun i=>c31 s*shape31 s i)
  (fun i=>a*n31 s i) cube (a*l31 s) (pitch31 s a) (square31 s a)

def link (A : ValuationSubring ℝ) [CharP (FieldAt A) 31] : LineSeries.Link ℝ K31 where
  ok := Falls A
  zero := .zero
  plus h k := h.add k
  minus h k := h.sub k
  times h k := h.mul k

lemma small {n : ℕ} (e : n<10) : (n:K31)+1≠0 := by
  interval_cases n <;> decide +kernel

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {t m : ℝ} {s a : K31}

namespace Node
variable (h : Node A G t m s a)
include h

lemma along : At4 A h.good.axes.T (fun i=>c31 s*shape31 s i) := by
  intro i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · simp only [shape31, Matrix.cons_val, mul_zero]
    exact (Falls.zero (A:=A))
  · simp only [shape31, Matrix.cons_val, mul_zero]
    exact (Falls.zero (A:=A))
  · simp only [shape31, Matrix.cons_val, mul_one]
    exact h.scale
  exact h.scale.mul h.dir

lemma stages : LineSeries.Paired (link A) (system h.good.axes) (seed s a) 9 := by
  refine ⟨h.near.base,h.along,fun i=>?_,fun i=>?_,h.near.radii,h.near.square,
    Falls.one,h.square_at,?_,?_,?_⟩
  · exact (Falls.nat 2).mul ((h.pitch_at.mul (h.near.base i)).add (h.along i))
  · exact h.size.mul (h.near.atN h.dir i)
  · intro n hn
    have z : ((n+1:ℕ):K31)≠0 := by rw [Nat.cast_add,Nat.cast_one];exact small (by omega)
    exact ((Falls.nat (n+1)).mul ((Falls.nat (n+1)).add Falls.one)).inv
      (mul_ne_zero z (small (by omega)))
  · intro n _
    have b:=Falls.nat (A:=A) (n+1)
    exact (Falls.one.sub ((b.mul (b.sub Falls.one)).div (.nat 2) (by decide))).mul h.rate
  intro n hn k _
  exact ((((Falls.nat 3).mul ((Falls.nat k).add .one)).add
    ((Falls.nat 2).mul (.nat (n-k)))).neg).div
      ((Falls.nat 2).mul ((Falls.nat n).add .one)) (mul_ne_zero (by decide) (small (by omega)))

lemma reads {n : ℕ} (e : n≤10) :
    Falls A (LineSeries.output (system h.good.axes) n) (LineSeries.output (seed s a) n) :=
  h.stages.row (n:=n) (by omega)

end Node

end

end LineSite
