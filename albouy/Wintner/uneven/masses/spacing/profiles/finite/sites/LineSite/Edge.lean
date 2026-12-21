module

public import LineSite.Body

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineArea LineBasis LineSeries Finset
open LineJet (lin Slot volume normTerm normSq factorAt loadTerm)

variable {D : Axes} {x : LineJet.Positions} {q : Tape ℝ} {n r : ℕ}
  {c : Col} {i j : Label}


lemma Match.norm (h : Match D x q n) (c : Col) (i j : Label) (e : r≤n+1) :
    sqRow (q.body c) i j r=(D.X j-D.X i)^2*scale c^2*
      normTerm (x (slot c)) (Beam.rel D.X D.T i j) (Beam.rel D.X D.Z i j) r := by
  rw [sqRow,LineSeries.sum_range,normTerm,Finset.mul_sum]
  apply sum_congr rfl
  intro k z
  rw [h.delta _ (show k≤n+1 by have:=mem_range.mp z;omega),
    h.delta _ (show r-k≤n+1 by omega)]
  ring

lemma Match.metric (h : Match D x q n) (i j : Label) (e : r≤n+1) :
    LineSeries.metric (system D) q.body i j r = (D.X j-D.X i)^2*
      normSq (table D) x (Beam.rel D.X D.T i j) (Beam.rel D.X D.Z i j) r := by
  rw [LineSeries.metric,h.norm _ _ _ e,h.norm _ _ _ e,h.norm _ _ _ e,normSq]
  simp only [slot,scale,system,init,table,Axes.data]
  ring

lemma Match.edge (h : Match D x q n) :
    updateEdge (system D) q n = factor D x (n+1) := by
  funext i j
  by_cases l : i=j
  · simp [updateEdge,l,factor,baseEdges]
  have d:=sub_ne_zero.mpr (D.separate.injective.ne (Ne.symm l))
  rw [updateEdge,ite_eq_right l,LineSeries.sum_range,factor,factorAt,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro k t
  have u:=mem_range.mp t
  rw [h.metric i j (show k+1≤n+1 by omega),h.atEdge _ (Nat.sub_le _ _),factor]
  change ((D.X j-D.X i)^2)⁻¹ * (Strait.weight n k * _) = _
  field_simp

def used (D : Axes) (q : Tape ℝ) (n : ℕ) : Mesh ℝ :=
  LineSeries.grow q.edge n (updateEdge (system D) q n)

lemma Match.used (h : Match D x q n) (z : r≤n+1) :
    LineSite.used D q n r = factor D x r := by
  unfold LineSite.used LineSeries.grow
  split
  next e => exact h.atEdge r e
  next => rw [show r=n+1 by omega,h.edge]

end

end LineSite
