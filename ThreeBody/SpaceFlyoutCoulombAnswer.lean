module

public import ThreeBody.SpaceFlyoutCoulombRational

/-! # Deciding recurrence once a bounded-pair escape has been certified -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}

lemma recurrence_iff (hp : p.Valid) (H : p.Flight hp D f) (ho : Outcome D f) :
    recurrent p = true ↔ Contacts f := by
  rw [recurrent_ok p hp]
  have hx : Sundman.ordinary (realize p.X) := by
    rw [←fromTrio_ok]
    exact p.ordinary hp
  exact (initial H ho hx).symm

lemma avoidance_iff (hp : p.Valid) (H : p.Flight hp D f) (ho : Outcome D f) :
    recurrent p = false ↔ ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  rw [←Bool.not_eq_true,recurrence_iff hp H ho]
  constructor
  · intro hn
    have h := Ejection.journey (show MaximalFlight _ _ _ D f from H)
    exact eventually_apart h ho (mt (recurrent_iff h ho).mpr hn)
  intro ha hc
  exact hc.excludes (ha.mono fun _ h => norm_pos_iff.mpr ((ordinary_edges _).mp h).2.1)

/-- None means no certificate by this stage. A Boolean is returned only
after the hypothesis that A escapes with BC bounded is proved. -/
def classify (p : Problem) (n : ℕ) : Option Bool :=
  if Enclosures.Partition.search p n then some (recurrent p) else none

def Indicates (f : ℝ → Triple3) (b : Bool) : Prop :=
  if b then Contacts f else ∀ᶠ t in atTop, Sundman.ordinary (f t)

lemma answer (hp : p.Valid) (H : p.Flight hp D f) (ho : Outcome D f) (b : Bool) :
    recurrent p = b ↔ Indicates f b := by
  cases b
  · exact avoidance_iff hp H ho
  exact recurrence_iff hp H ho

theorem classify_sound {b : Bool} (hh : classify p n = some b) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Outcome D f ∧ Indicates f b := by
  unfold classify at hh
  split at hh
  next hs =>
    obtain ⟨hp,ht⟩ := Enclosures.Partition.search_sound hs
    exact ⟨hp,fun D f H => ⟨ht D f H,(answer hp H (ht D f H) b).mp (Option.some.inj hh)⟩⟩
  contradiction

theorem classify_iff (hp : p.Valid) (H : p.Flight hp D f) (b : Bool) :
    (∃ n, classify p n = some b) ↔ Outcome D f ∧ Indicates f b := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨_,hh⟩ := classify_sound hn
    exact hh D f H
  rintro ⟨ho,hb⟩
  obtain ⟨n,hn⟩ := ((Enclosures.Partition.finds hp H).mp ho).exists
  exact ⟨n,by simp only [classify,hn,ite_true,(answer hp H ho b).mpr hb]⟩

theorem classify_eventual (hp : p.Valid) (H : p.Flight hp D f) (b : Bool) :
    (∀ᶠ n in atTop, classify p n = some b) ↔ Outcome D f ∧ Indicates f b := by
  constructor
  · exact fun hh => (classify_iff hp H b).mp hh.exists
  rintro ⟨ho,hb⟩
  filter_upwards [(Enclosures.Partition.finds hp H).mp ho] with n hn
  simp only [classify,hn,ite_true,(answer hp H ho b).mpr hb]

end Tidal.LongRange

end ThreeBody.Space
