import ImpulseBridgeOpen

/-! Rank for the physical projection formula with arbitrary masses and any twelve shifts. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

variable {m : Data}

def impulse (m : Data) (s : ℝ) (p : State) :=
  let r := projected (factors m) (PathForce.A m) s
  r .x p + r .y p + r .z p

def row (m : Data) (s : Fin 12 → ℝ) (p : State) (i : Fin 12) :=
  impulse m (s i) p

theorem Eligible.read (g : Eligible m p) (s : ℝ) :
    impulse m s p = reading (factors m) (PathForce.A m) s p := by
  have k : Good (factors m) (PathForce.A m) p := g
  simp only [impulse,reading,represent k]

theorem Eligible.freedom (g : Eligible m p) (s t : ℝ) :
    Apart (p.1 + s • PathForce.A m p.2 + t • p.2) := by
  have k : Good (factors m) (PathForce.A m) p := g
  exact fun e => (length_pos_iff _).mpr (k.apart_at s t e)

theorem Eligible.germ (g : Eligible m p) (s : Fin 12 → ℝ) :
    row m s =ᶠ[𝓝 p] readings (factors m) (PathForce.A m) s :=
  (eligible_near g).mono fun _ b => funext fun i => b.read (s i)

theorem Eligible.diff (g : Eligible m p) (s : Fin 12 → ℝ) :
    DifferentiableAt ℝ (row m s) p := by
  have k : Good (factors m) (PathForce.A m) p := g
  exact (k.total s).congr_of_eventuallyEq (g.germ s)

/-- Any twelve distinct real shifts work. The velocity condition and
all three height and distinctness tests are strict at the base point. -/
theorem Eligible.rank (g : Eligible m p) (d : Function.Injective s) :
    Function.Injective (fun i => fderiv ℝ (row m s) p (slice p.2 i)) := by
  have k : Good (factors m) (PathForce.A m) p := g
  rw [(g.germ s).fderiv_eq]
  exact k.rank d

end
end Three.ImpulseBridge
