module

public import LineEven.Nodes

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard
open LineSite (K31 Falls At4 )

/-- The two inverse columns at the ordered sites 0, 2, 4, 6. -/
def bRow : List4 K31 := ![4,22,9,27]
def cRow : List4 K31 := ![15,28,5,8]

def offsets : Edges K31 := Edges.form 4 6

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

structure Six (A : ValuationSubring ℝ) [CharP (FieldAt A) 31] (G : Frame) : Prop where
  p : Falls A G.gaps.P offsets.P
  q : Falls A G.gaps.Q offsets.Q
  r : Falls A G.gaps.R' offsets.R'
  s : Falls A G.gaps.S offsets.S
  t : Falls A G.gaps.T offsets.T
  u : Falls A G.gaps.U offsets.U

lemma Near.six (h : Near A G) : Six A G :=
  ⟨LineSite.Falls.one.div (.nat 4) (by decide), LineSite.Falls.one.div (h.x.pow 2) (by decide),
   LineSite.Falls.one.div (h.y.pow 2) (by decide),
   LineSite.Falls.one.div ((h.x.sub (.nat 2)).pow 2) (by decide),
   LineSite.Falls.one.div ((h.y.sub (.nat 2)).pow 2) (by decide),
   LineSite.Falls.one.div ((h.y.sub h.x).pow 2) (by decide)⟩

lemma Six.pf (s : Six A G) : Falls A G.gaps.pf offsets.pf :=
  ((s.p.mul s.u).sub (s.q.mul s.t)).add (s.r.mul s.s)

set_option maxHeartbeats 800000 in
lemma Six.solve_at (s : Six A G) {m : List4 ℝ} {m' : List4 K31} (h : At4 A m m') :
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

end LineEven
