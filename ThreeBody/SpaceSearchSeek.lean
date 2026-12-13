module

public import ThreeBody.SpaceSearchTry

/-! # An uncapped prefix search with an erased proof of eventual success -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {M : Masses} {m : Weights} {p : Packet} {n k j d : ℕ}
  {s : ℕ → Prefix} {u : Prefix}

def WillHit (s : ℕ → Prefix) (m : Weights) (ε : ℚ) : Prop :=
  ∃ j, (tryLevel s m ε j).isSome = true

theorem willHit (m : Weights) (hs : Supply s a T) (D : DiskData v a)
    (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) : WillHit s m ε := by
  obtain ⟨j,hj⟩ := (hit_iff hs.accurate D hε).mpr hr
  refine ⟨j,?_⟩
  rw [tryLevel_eq m hs]
  simp only [hj,ite_true,Option.isSome_some]

/-- The least successful index occurs only inside erased proof obligations.
The running program does not search a second time for that index. -/
def seek (s : ℕ → Prefix) (m : Weights) (ε : ℚ) (h : WillHit s m ε) (i : ℕ)
    (hi : i ≤ Nat.find h) : {p : Packet // tryLevel s m ε (Nat.find h) = some p} :=
  match he : tryLevel s m ε i with
  | some p => ⟨p,by
    have hle : Nat.find h ≤ i := Nat.find_min' h (by simp [he])
    rw [le_antisymm hle hi,he]⟩
  | none => seek s m ε h (i+1) (by
    have hn := Nat.find_spec h
    have hne : i ≠ Nat.find h := by
      intro hi'
      rw [← hi',he] at hn
      contradiction
    omega)
termination_by Nat.find h - i
decreasing_by
  have hn := Nat.find_spec h
  have hne : i ≠ Nat.find h := by
    intro hi'
    rw [← hi',he] at hn
    contradiction
  omega

def forecastPrefix (s : ℕ → Prefix) (m : Weights) (ε : ℚ)
    (hs : Supply s a T) (D : DiskData v a) (hε : 0 < ε)
    (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) : Packet :=
  (seek s m ε (willHit m hs D hε hr) 0 (Nat.zero_le _)).val

theorem forecastPrefix_spec (hm : Reliable m M) (hs : Supply s a T) (D : DiskData v a)
    (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) :
    let p := forecastPrefix s m ε hs D hε hr
    p.AccurateFor M a T ∧ p.verify ε = some p.output ∧
    ∀ u, |u| < 1 → stamp (v u) = T → ‖projected M (v u) - realize p.output‖ < (ε:ℝ) := by
  have h := (seek s m ε (willHit m hs D hε hr) 0 (Nat.zero_le _)).property
  obtain ⟨ha,hv⟩ := tryLevel_spec hm hs h
  exact ⟨ha,hv,fun u hu he => ((Packet.verified hv ha D).2 u hu he).2.2⟩

end Search

end ThreeBody.Space
