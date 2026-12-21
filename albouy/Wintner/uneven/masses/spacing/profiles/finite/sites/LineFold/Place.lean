module

public import LineFold.Transfer
public import LineChart.Missing
public import LineGuard.Special

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries
open Four LineChart


/-- The residue assumptions refer only to the two variable sites. -/
structure Near (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (G : Frame) : Prop where
  x : Red A G.u 3
  y : Red A G.v 6

def Chart (G : Frame) :=
  ∃ (A : ValuationSubring ℝ) (p : CharP (FieldAt A) 67), @Near A p G

theorem exact_sites : Chart ⟨3,6,by norm_num,by norm_num⟩ := by
  obtain ⟨A,c⟩:=LineGuard.one_place
  exact ⟨A,c,.nat 3,.nat 6⟩

theorem generic {G : Frame} (h : AlgebraicIndependent ℚ ![G.u,G.v]) : Chart G := by
  obtain ⟨A,c,a⟩:=LineGuard.prescribe h ![3,6]
  have r (i : Fin 2) : Red A (![G.u,G.v] i) ((![3,6] i : ℕ):F) := by
    rw [Red,map_natCast]
    exact a i
  exact ⟨A,c,r 0,r 1⟩

def nodes : List4 F := sites 3 6
lemma apart (i j : Label) (d : i≠j) : nodes j-nodes i≠0 :=
  (show ∀ i j:Label,i≠j → nodes j-nodes i≠0 by decide +kernel) i j d

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}

def At4 (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (u : List4 ℝ) (x : List4 F) :=
  ∀ i, Red A (u i) (x i)

namespace Near

variable (h : Near A G)
include h

lemma base : At4 A G.X nodes := by
  intro i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · exact .zero
  · exact .nat 2
  · exact h.x
  exact h.y

lemma bit : Red A G.bit 2 := by
  rw [show (2:F)=6/3 by decide +kernel]
  exact h.y.div h.x (by decide)

lemma tip : Red A G.tip 4 := by
  rw [show (4:F)=(6-2)/(3-2) by decide +kernel]
  exact (h.y.sub (.nat 2)).div (h.x.sub (.nat 2)) (by decide)

end Near

/-- The two inverse columns at the ordered sites 0, 2, 3, 6. -/
def bRow : List4 F := ![55,4,42,33]
def cRow : List4 F := ![38,55,1,37]

def offsets : Edges F := Edges.form 3 6

structure Six (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (G : Frame) : Prop where
  p : Red A G.gaps.P offsets.P
  q : Red A G.gaps.Q offsets.Q
  r : Red A G.gaps.R' offsets.R'
  s : Red A G.gaps.S offsets.S
  t : Red A G.gaps.T offsets.T
  u : Red A G.gaps.U offsets.U

lemma Near.six (h : Near A G) : Six A G :=
  ⟨Red.one.div (.nat 4) (by decide), Red.one.div (h.x.pow 2) (by decide),
   Red.one.div (h.y.pow 2) (by decide),
   Red.one.div ((h.x.sub (.nat 2)).pow 2) (by decide),
   Red.one.div ((h.y.sub (.nat 2)).pow 2) (by decide),
   Red.one.div ((h.y.sub h.x).pow 2) (by decide)⟩

lemma Six.pf (s : Six A G) : Red A G.gaps.pf offsets.pf :=
  ((s.p.mul s.u).sub (s.q.mul s.t)).add (s.r.mul s.s)

set_option maxHeartbeats 800000 in
lemma Six.solve_at (s : Six A G) {m : List4 ℝ} {m' : List4 F} (h : At4 A m m') :
    At4 A (solve G.gaps m) (solve offsets m') := by
  have k : offsets.pf≠0:=by decide +kernel
  intro i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · exact (((s.u.neg.mul (h 1)).add (s.t.mul (h 2))).sub (s.s.mul (h 3))).div s.pf k
  · exact (((s.u.mul (h 0)).sub (s.r.mul (h 2))).add (s.q.mul (h 3))).div s.pf k
  · exact (((s.t.neg.mul (h 0)).add (s.r.mul (h 1))).sub (s.p.mul (h 3))).div s.pf k
  exact (((s.s.mul (h 0)).sub (s.q.mul (h 1))).add (s.p.mul (h 2))).div s.pf k

set_option maxHeartbeats 800000

lemma Near.atB (h : Near A G) : At4 A G.B bRow := by
  have e : solve offsets (fun _=>1) = bRow := by
    funext i
    exact (show ∀ j,solve offsets (fun _=>1) j=bRow j by decide +kernel) i
  rw [←e]
  exact h.six.solve_at (fun _=>.one)

lemma Near.atC (h : Near A G) : At4 A G.C cRow := by
  have e : solve offsets (fun j=> -nodes j) = cRow := by
    funext i
    exact (show ∀ j,solve offsets (fun k=> -nodes k) j=cRow j by decide +kernel) i
  rw [←e]
  exact h.six.solve_at (fun j=>(h.base j).neg)

end

end LineFold
