module

public import LineSite.Seed
public import LineSeries.Algebra

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineArea LineBasis LineSeries Finset
open LineJet (lin Slot volume normTerm normSq factorAt loadTerm)

/-! Reconstruct the four bodies, relative to the first one, from the three
components of a column. This works for arbitrary coefficients, without a
planarity premise or a positive squared height. -/

def point (D : Axes) (p : LineJet.Row ℝ) (i : Label) :=
  D.X i*p .first + D.T i*p .second + D.Z i*p .third

def slot : Col → Slot
  | .long => .first
  | .side => .second
  | .top => .third

def scale : Col → ℝ
  | .side => 2
  | _ => 1

def body (D : Axes) (x : LineJet.Positions) (c : Col) (n : ℕ) (i : Label) :=
  scale c*point D (x (slot c) n) i

def factor (D : Axes) (x : LineJet.Positions) (n : ℕ) (i j : Label) :=
  baseEdges D.X i j *
    factorAt (table D) x n (Beam.rel D.X D.T i j) (Beam.rel D.X D.Z i j)

structure Match (D : Axes) (x : LineJet.Positions) (q : Tape ℝ) (n : ℕ) : Prop where
  atBody : ∀ c k,k≤n+1 → q.body c k=body D x c k
  atEdge : ∀ k,k≤n → q.edge k=factor D x k

variable {D : Axes} {x : LineJet.Positions} {q : Tape ℝ} {n r : ℕ}
  {c : Col} {i j : Label}

lemma launch (h : Steps (table D) x) : Match D x (start (system D)) 0 := by
  constructor
  · intro c k z
    funext i
    interval_cases k
    · rw [body,h.start]
      cases c <;> simp [start,LineSeries.grow,initial,LineJet.basis,slot,scale,point,LineJet.triple,system,init]
    · rw [body,h.speed]
      cases c <;> simp [start,LineSeries.grow,speed,slot,scale,point,LineJet.next,LineJet.triple,system,init,
        table,Axes.data,mul_comm]
  intro k z
  obtain rfl:=Nat.eq_zero_of_le_zero z
  funext i j
  change baseEdges D.X i j=factor D x 0 i j
  rw [factor,factorAt,mul_one]

lemma pair (D : Axes) (p : LineJet.Row ℝ) (i j : Label) :
    point D p j - point D p i=(D.X j-D.X i)*
      lin p (Beam.rel D.X D.T i j) (Beam.rel D.X D.Z i j) := by
  by_cases h : j=i
  · simp [h]
  have a:=sub_ne_zero.mpr (D.separate.injective.ne h)
  unfold point lin Beam.rel
  field_simp
  ring

lemma Match.delta (h : Match D x q n) (c : Col) (z : r≤n+1) (i j : Label) :
    diff (q.body c r) i j=(D.X j-D.X i)*scale c*
      lin (x (slot c) r) (Beam.rel D.X D.T i j) (Beam.rel D.X D.Z i j) := by
  rw [h.atBody _ _ z,diff,body,body,←mul_sub,pair]
  ring

lemma column_point (D : Axes) (p : LineJet.Row ℝ) : D.column (point D p)=p := by
  have k : D.det≠0:=D.free
  funext i
  cases i <;>
    simp only [Axes.column, LineJet.triple, Axes.rest, Axes.lead,point,Axes.X,
      Axes.T, Axes.Z, sites, EqualStep.shape, Matrix.cons_val] <;>
    field_simp <;> (try unfold Axes.det) <;> ring

end

end LineSite
