module

public import ThreeBody.SpatialAbsolute
public import ThreeBody.SpatialDirectCertificate

/-! # A position forecast from masses, positions, velocities and a time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Search

structure Result where
  certificate : Packet
  xyz : Positions

def Result.Correct (y : Result) (ε : ℚ) (T : ℝ) (D : Set ℝ) (f : ℝ → Triple3) :=
  y.certificate.verify (ε/2) = some y.certificate.output ∧
    T ∈ D ∧ ‖f T - realize y.xyz‖ < (ε:ℝ)

namespace System

variable (s : System) (X V : Trio) (h : Ordinary X) (t : Number) (ε : ℚ)

def finish (p : Packet) : Result :=
  ⟨p,restore (s.drift X V t) ε p.output⟩

/-- The level limit bounds the search over Taylor orders.
Each level can increase working precision as often as needed. -/
def ask (d : ℕ) : Option Result :=
  ((s.request X V h t).upTo (ε/2) d).map (s.finish X V t ε)

def CanAnswer := (s.request X V h t).Succeeds (ε/2)

def answer (ha : s.CanAnswer X V h t ε) : Result :=
  s.finish X V t ε ((s.request X V h t).answer (ε/2) ha)

variable {s X V t ε} {D : Set ℝ} {f : ℝ → Triple3}
  {d : ℕ} {y : Result}

theorem final_error {p : Packet} (he : 0 < ε)
    (hv : p.verify (ε/2) = some p.output) (ht : t.val ∈ D)
    (ho : ‖f t.val - restoreAt s.physical (points X) (points V) t.val (realize p.output)‖ <
      ((ε/2:ℚ):ℝ)) :
    (s.finish X V t ε p).Correct ε t.val D f := by
  refine ⟨hv,ht,?_⟩
  have hm := drift_error he (s.drift X V t) p.output
  rw [drift_ok] at hm
  rw [Rat.cast_div,Rat.cast_ofNat] at ho
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add ho hm)
  rw [add_halves] at ha
  exact ha

variable (H : MaximalFlight s.physical (points X) (points V) D f)
include H

theorem certified (he : 0 < ε) (hy : s.ask X V h t ε d = some y) :
    y.Correct ε t.val D f := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨_,hv,ht,ho⟩ := (s.request_ok X V h t).bounded H hp
  exact final_error he hv ht ho

theorem complete (he : 0 < ε) :
    t.val ∈ D ↔ ∃ y, ∀ᶠ d in atTop, s.ask X V h t ε d = some y := by
  constructor
  · intro ht
    obtain ⟨p,hp⟩ := ((s.request_ok X V h t).stops H
      (show 0 < ε/2 by positivity)).mp ht
    refine ⟨s.finish X V t ε p,?_⟩
    filter_upwards [hp] with d hd
    rw [ask,hd,Option.map_some]
  rintro ⟨y,hy⟩
  obtain ⟨_,hd⟩ := hy.exists
  exact (certified h H he hd).2.1

theorem can_answer (he : 0 < ε) : s.CanAnswer X V h t ε ↔ t.val ∈ D :=
  (s.request_ok X V h t).halts H (by positivity)

theorem answer_ok (he : 0 < ε) (ha : s.CanAnswer X V h t ε) :
    (s.answer X V h t ε ha).Correct ε t.val D f := by
  obtain ⟨_,hv,ht,ho⟩ := (s.request_ok X V h t).answer H ha
  exact final_error he hv ht ho

end System

end ThreeBody.Space.Enclosures
