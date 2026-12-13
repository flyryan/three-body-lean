module

public import ThreeBody.SpaceSearchSupply

/-! # One table load at each attempted level, with an optional search cap -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {M : Masses} {m : Weights} {p : Packet} {n k j d : ℕ}
  {s : ℕ → Prefix} {u : Prefix}

/-- Inner loop. Only a materialized table is in scope, even while finding
a bracket, bisecting it, verifying the endpoints and issuing a packet. -/
@[noinline] def Prefix.runLevel (u : Prefix) (m : Weights) (ε : ℚ) (j : ℕ) : Option Packet :=
  u.trial m ε (stage u.localData ε j)

/-- One call to the supplier for this order. -/
def tryLevel (s : ℕ → Prefix) (m : Weights) (ε : ℚ) (j : ℕ) : Option Packet :=
  (s (stageOrder j)).runLevel m ε j

/-- Evaluate levels 0 through d, stopping after the first certificate.
The search keeps the packet from the successful level. -/
def tryUpTo (s : ℕ → Prefix) (m : Weights) (ε : ℚ) : ℕ → Option Packet
  | 0 => tryLevel s m ε 0
  | d+1 => match tryUpTo s m ε d with
    | some p => some p
    | none => tryLevel s m ε (d+1)

theorem tryLevel_spec (hm : Reliable m M) (hs : Supply s a T)
    (h : tryLevel s m ε j = some p) :
    p.AccurateFor M a T ∧ p.verify ε = some p.output :=
  Prefix.trial_spec hm (hs.good_stage (s (stageOrder j)).localData ε j) h

theorem tryUpTo_spec (hm : Reliable m M) (hs : Supply s a T)
    (h : tryUpTo s m ε d = some p) :
    p.AccurateFor M a T ∧ p.verify ε = some p.output := by
  induction d with
  | zero => exact tryLevel_spec hm hs (j := 0) h
  | succ d ih =>
    rw [tryUpTo] at h
    split at h
    · rename_i p' he
      exact ih (he.trans h)
    exact tryLevel_spec hm hs (j := d+1) h

theorem tryLevel_eq (m : Weights) (hs : Supply s a T) (ε : ℚ) (j : ℕ) :
    tryLevel s m ε j =
      let b := stage (assembled s) ε j
      if check (assembled s) ε b then some (issue (assembled s) m b) else none := by
  have he := supply_at_stage s ε j
  have hg := hs.good_stage (assembled s) ε j
  simp only [tryLevel,Prefix.runLevel,supply_stage,Prefix.trial,hg.size,true_and,
    he.check_eq,he.issue_eq]

/-- Exact packet equality, including every coefficient and both mass
fractions. The assembled oracle occurs only in the statement and proof. -/
theorem tryUpTo_eq (m : Weights) (hs : Supply s a T) (ε : ℚ) (d : ℕ) :
    tryUpTo s m ε d = forecastUpTo (assembled s) m ε d := by
  induction d with
  | zero =>
    rw [tryUpTo,tryLevel_eq m hs,forecastUpTo,firstUpTo]
    dsimp only
    split <;> rfl
  | succ d ih =>
    rw [tryUpTo,ih,forecastUpTo,forecastUpTo,firstUpTo]
    cases h : firstUpTo (assembled s) ε d with
    | some j => rfl
    | none =>
      simp only [Option.map_none,tryLevel_eq m hs]
      split <;> rfl

theorem tryUpTo_eventually (s : ℕ → Prefix) (m : Weights) (hs : Supply s a T)
    (D : DiskData v a) (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) :
    ∃ p, ∀ᶠ d in atTop, tryUpTo s m ε d = some p := by
  refine ⟨forecast (assembled s) m ε hs.accurate D hε hr,?_⟩
  filter_upwards [forecastUpTo_eventually m hs.accurate D hε hr] with d hd
  exact (tryUpTo_eq m hs ε d).trans hd

theorem tryUpTo_iff (hm : Reliable m M) (hs : Supply s a T) (D : DiskData v a) (hε : 0 < ε) :
    (∃ d p, tryUpTo s m ε d = some p) ↔ ∃ u, |u| < 1 ∧ stamp (v u) = T := by
  constructor
  · rintro ⟨d,p,hp⟩
    obtain ⟨hg,hv⟩ := tryUpTo_spec hm hs hp
    exact (Packet.verified hv hg D).1.exists
  intro hr
  obtain ⟨p,hp⟩ := tryUpTo_eventually s m hs D hε hr
  obtain ⟨d,hd⟩ := hp.exists
  exact ⟨d,p,hd⟩

end Search

end ThreeBody.Space
