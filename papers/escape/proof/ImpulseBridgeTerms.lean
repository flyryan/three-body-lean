import ImpulseGeometryFinal
import PathForceFinal

/-! The twelve scalar functions of the initial state, with their physical first variations. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

def term (c : Edge → ℝ) (A : Point → Point) (t : ℝ) (e : Edge) (p : State) :=
  weight c e p * (2 * (t + shift A e p)) / ((t + shift A e p)^2 + height A e p)

def reading (c : Edge → ℝ) (A : Point → Point) (t : ℝ) (p : State) :=
  term c A t .x p + term c A t .y p + term c A t .z p

def readings (c : Edge → ℝ) (A : Point → Point) (s : Fin 12 → ℝ) (p : State)
    (i : Fin 12) := reading c A (s i) p

structure Good (c : Edge → ℝ) (A : Point → Point) (p : State) : Prop where
  velocity : edgeAt p.2 .x ×₃ edgeAt p.2 .y ≠ 0
  hi : ∀ e, 0 < height A e p
  wi : ∀ e, 0 < c e
  apart : ∀ e f, e ≠ f → shift A e p ≠ shift A f p ∨ height A e p ≠ height A f p
  smooth : DifferentiableAt ℝ A p.2

lemma Good.nonzero (b : Good c A p) (e : Edge) : edgeAt p.2 e ≠ 0 :=
  velocity_edges b.velocity e

def Good.base (b : Good c A p) (e : Edge) : Impulse.Datum where
  d := shift A e p
  h := height A e p
  w := weight c e p
  hi := b.hi e
  wi := div_pos (b.wi e) (lt_of_le_of_ne (Real.sqrt_nonneg _)
    ((length_pos_iff _).mpr (b.nonzero e)).symm)

lemma Good.split (b : Good c A p) {e f : Edge} (h : e ≠ f) :
    Impulse.distinct (b.base e) (b.base f) :=
  b.apart e f h

def Good.delta (_b : Good c A p) (e : Edge) (i : Input) : Impulse.Variation where
  d := fderiv ℝ (shift A e) p (slice p.2 i)
  h := fderiv ℝ (height A e) p (slice p.2 i)
  w := fderiv ℝ (weight c e) p (slice p.2 i)

end
end Three.ImpulseBridge
