module

public import ThreeBody.SpaceReadRestart

/-! # Recovering genuine initial positions, velocities and the signed time back to contact -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

/-- The three inputs which a Cartesian initial-value solver needs. -/
structure Cartesian where
  x : Trio
  v : Trio
  time : Number

/-- No totalized inverse is read at a zero of a radius. -/
def RegularSample (b : Sampler) : Prop :=
  ∃ A : Sphere, Computes b A ∧ 0 < A.2.2 ∧ 0 < vol (unpack A)

variable {b : Sampler} {sys : Enclosures.System} {a : Cartesian}

lemma RegularSample.consistent (h : RegularSample b) : Consistent b := by
  obtain ⟨A,ha,_⟩ := h
  exact ⟨A,ha⟩

lemma RegularSample.pos (h : RegularSample b) : 0 < (nameRow b h.consistent).2.2.val := by
  obtain ⟨A,ha,hp,_⟩ := h
  exact height_pos (nameRow_ok _ ha) hp

def observation (sys : Enclosures.System) (b : Sampler) (h : RegularSample b) :=
  observe sys (nameRow b h.consistent) h.pos

lemma RegularSample.nz (h : RegularSample b) (sys : Enclosures.System) :
    Nonzero (observation sys b h).frame := by
  obtain ⟨A,ha,_,hv⟩ := h
  exact (observe_nonzero (nameRow_ok _ ha)).mpr hv

/-- Times supplied to the ordinary solver are relative to its new start.
An earlier observation produces a positive time to the original contact. -/
def recover (sys : Enclosures.System) (b : Sampler) (h : RegularSample b) : Cartesian :=
  let o := observation sys b h
  ⟨o.x,o.speeds sys (h.nz sys),o.time.negate⟩

def Matches (a : Cartesian) (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) : Prop :=
  Ordinary a.x ∧ points a.x = orbit M e z t ∧ points a.v = speed M e z t ∧ a.time.val = -t

theorem recover_ok (H : Run sys.physical e z)
    (hb : Computes b (globe sys.physical e z s)) (h : RegularSample b)
    (ho : Sundman.ordinary (orbit sys.physical e z (stamp (globe sys.physical e z s)))) :
    Matches (recover sys b h) sys.physical e z (stamp (globe sys.physical e z s)) := by
  have ha := nameRow_ok h.consistent hb
  have hx : points (recover sys b h).x = orbit sys.physical e z (stamp (globe sys.physical e z s)) :=
    (observe_position ha).trans (H.globe_positions s)
  refine ⟨?_,hx,(observe_speed ha (h.nz sys)).trans (H.globe_velocities s),?_⟩
  · rwa [Ordinary,hx]
  change (clockValue _ _).negate.val = _
  rw [Number.val_negate,clockValue_ok ha]

theorem Matches.maximal (ha : Matches a M e z t) (H : Run M e z)
    (hall : lifetime M e z = univ) :
    MaximalFlight M (points a.x) (points a.v) univ (fun r => orbit M e z (t+r)) := by
  obtain ⟨ho,hx,hv,_⟩ := ha
  rw [hx,hv]
  rw [Ordinary,hx] at ho
  exact restarted H hall ho

theorem Matches.impact (ha : Matches a M e z t) (H : Run M e z)
    (hall : lifetime M e z = univ) {D : Set ℝ} {f : ℝ → Triple3}
    (hf : MaximalFlight M (points a.x) (points a.v) D f) :
    D = univ ∧ f a.time.val = pos M (z 0) := by
  obtain ⟨ho,hx,hv,ht⟩ := ha
  rw [hx,hv] at hf
  rw [Ordinary,hx] at ho
  rw [ht]
  exact reappears H hall ho hf

end Reading

end ThreeBody.Space
