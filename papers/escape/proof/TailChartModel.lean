import TailKernelFinal

/-! A regular equation with prescribed velocity and constant term at infinity. -/
namespace Three.TailChart
noncomputable section
open RealPhase PathForce TailKernel Filter Topology

abbrev Track := TailKernel.Path
abbrev Params := ℝ × Point × Point

def state (a : Point) (H : Track) := move (promote a) H coordR
def R (m : Data) (a : Point) (H : Track) := secant m (promote a) H coordR

def drive (m : Data) (k : ℝ) (a b : Point) : Track := fun i =>
  b i • coordR + (2*k*A m a i) • logR

def Free (a b : Point) := ∀ r : J, Apart (a + (r:ℝ)^2 • b)

structure Sol (m : Data) (k : ℝ) (a b : Point) (H : Track) : Prop where
  away : Apart a
  safe : Safe (state a H)
  eq : H = drive m k a b + k • L (R m a H)

variable {m : Data} {a b : Point} {k : ℝ} {H : Track}

theorem line (a : Point) (H : Track) (r : J) :
    view (state a H) r = a + (r:ℝ) • view H r := by
  rw [state,view_move,view_promote]
  rfl

theorem drive_at (m : Data) (k : ℝ) (a b : Point) (r : J) :
    view (drive m k a b) r = (r:ℝ) • b + (2*k*((r:ℝ)*Real.log r)) • A m a := by
  funext i
  change b i * (r:ℝ) + (2*k*A m a i) * ((r:ℝ)*Real.log r) =
    (r:ℝ)*b i + (2*k*((r:ℝ)*Real.log r)) * A m a i
  ring

theorem view_free (m : Data) (a b : Point) (r : J) :
    view (state a (drive m 0 a b)) r = a + (r:ℝ)^2 • b := by
  rw [line, drive_at]
  simp [smul_smul, sq]

theorem Free.away (h : Free a b) : Apart a := by
  have t := h 0
  rw [show ((0:J):ℝ)=0 from rfl] at t
  simpa using t

theorem Free.safe (h : Free a b) (m : Data) : Safe (state a (drive m 0 a b)) := by
  intro r
  rw [view_free]
  exact h r

theorem free_zero (d : Apart a) : Free a 0 := by
  intro r
  simpa using d

theorem Sol.sample (u : Sol m k a b H) (r : J) :
    view H r = (r:ℝ) • b + (2*k*((r:ℝ)*Real.log r)) • A m a + k • view (L (R m a H)) r := by
  have t := congrArg (fun f => view f r) u.eq
  simpa only [view_add, drive_at, view_smul] using t

theorem Sol.at_zero (u : Sol m k a b H) : view H 0 = 0 := by
  rw [u.sample, L_zero, show ((0:J):ℝ)=0 from rfl]
  simp

theorem Sol.force (u : Sol m k a b H) (r : J) :
    A m (view (state a H) r) = A m a + (r:ℝ) • view (R m a H) r := by
  have t := PathForce.value m (safe_promote u.away) u.safe r
  rw [←view_move, view_promote] at t
  exact t

end
end Three.TailChart
