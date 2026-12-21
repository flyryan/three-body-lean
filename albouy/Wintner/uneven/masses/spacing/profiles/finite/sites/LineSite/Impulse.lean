module

public import LineSite.Edge

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineArea LineBasis LineSeries Finset
open LineJet (lin Slot volume normTerm normSq factorAt loadTerm)

variable {D : Axes} {x : LineJet.Positions} {q : Tape ℝ} {n r : ℕ}
  {c : Col} {i j : Label}

def force (D : Axes) (x : LineJet.Positions) (c : Col) (r : ℕ) :=
  D.ordered (loadTerm (table D) x r (slot c))

lemma Match.pull (h : Match D x q n) (c : Col) (i : Label) :
    LineSeries.pull D.mass (LineSite.used D q n) (q.body c) (n+1) i =
      scale c*force D x c (n+1) i := by
  rw [LineSeries.pull,plus_univ,force,Axes.ordered,Strait.mean,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  split
  next e => simp [e,Strait.pull]
  next =>
    rw [LineSeries.sum_range,loadTerm,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro k z
    have l : k≤n+1:=Nat.lt_succ_iff.mp (mem_range.mp z)
    rw [h.used l,h.delta c (Nat.sub_le _ _),factor,Strait.pull,baseEdges]
    ring

lemma coil (a : Steps (table D) x) (c : Col) (n : ℕ) (i : Label) :
    body D x c (n+2) i =
      (1*((((n+1:ℕ):ℝ))*(((n+1:ℕ):ℝ)+1))⁻¹) *
        ((scale c*force D x c (n+1) i-scale c*force D x c (n+1) 0) +
          (LineJet.shift (n+1)*D.rate)*body D x c (n+1) i) := by
  have k (j : Slot) : (table D).obs j (loadTerm (table D) x (n+1) (slot c))=
      D.column (force D x c (n+1)) j := rfl
  rw [←mul_sub,D.line (force D x c (n+1)) i,body,point,body,point]
  simp only [a.step _ _ (n+1) (by omega),k]
  have ha : (table D).a=1:=rfl
  have hr : (table D).rate=D.rate:=rfl
  rw [ha,hr]
  ring

lemma Match.update (h : Match D x q n) (a : Steps (table D) x) (c : Col) :
    updateBody (system D) (LineSite.used D q n) (q.body c) (n+1)=body D x c (n+2) := by
  funext i
  rw [updateBody]
  change 1 * (system D).gain (n+1) * ((LineSeries.pull D.mass (LineSite.used D q n) (q.body c) (n+1) i-
    LineSeries.pull D.mass (LineSite.used D q n) (q.body c) (n+1) 0)+
    (LineJet.shift (n+1)*D.rate)*q.body c (n+1) i)=_
  rw [h.pull,h.pull,h.atBody _ _ le_rfl,coil a c n i]
  rfl

lemma Match.advance (h : Match D x q n) (a : Steps (table D) x) :
    Match D x (LineSeries.advance (system D) n q) (n+1) := by
  refine ⟨?_,fun _ z=>h.used z⟩
  intro c k t
  change LineSeries.grow (q.body c) (n+1) (updateBody (system D) (LineSite.used D q n) (q.body c) (n+1)) k=_
  unfold LineSeries.grow
  split
  next e => exact h.atBody c k e
  next => rw [show k=n+2 by omega,h.update a]

lemma run_match (a : Steps (table D) x) (n : ℕ) :
    Match D x (run (system D) n) n := by
  induction n with
  | zero => exact launch a
  | succ n ih => rw [run];exact ih.advance a

end

end LineSite
