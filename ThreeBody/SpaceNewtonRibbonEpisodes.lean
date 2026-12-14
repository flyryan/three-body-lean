module

public import ThreeBody.SpaceNewtonRibbonLandmarks

/-! # Counting connected components of all close times on the real-parameter family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

variable {ws : List Piece} {T : ℚ} {τ : Fin ts.length → ℝ} {c : ℕ → ℚ}

lemma safe_transfer (H : MaximalFlight M Q V D F) (hs : Safe (filled M Q V D F) t) :
    Safe F t := by
  classical
  by_cases ht : t ∈ D
  · intro i
    rw [distance,(inside H ht).eq_of_nhds]
    exact hs i
  have ha := hs .ab
  norm_num [distance,edge,filled,ht,pick,gaps,diag] at ha

/-- The separating times are chosen once for the whole parameter interval. -/
theorem windows (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (H : MaximalFlight M Q V D F) (hx : |x| ≤ 1)
    (hq : ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ)) (hv : ‖V-b₁.rate x‖ ≤ (b₁.ev:ℝ))
    (hs : accepts C b₁ ts T ws = true)
    (hw : divides C.size b₁.clock ts T (ws.map (band C.size)) c = true)
    (hd : Icc (0:ℝ) T ⊆ D) (he : Listing C.size F x 0 T ts τ) :
    Windows F 0 T (ts.map (report C.size)) (timesAt C.size ts τ)
      (fun i => (c i.val:ℝ)) := by
  obtain ⟨hfirst,hlast,hguard,hbox⟩ := of_decide_eq_true hw
  have hh := he.enumeration hx
  refine ⟨hh,?_,?_,fun p t ht => (flight_distance H (hd ht) p).continuousWithinAt,?_,?_⟩
  · change (c 0:ℝ) = 0
    rw [hfirst,Rat.cast_zero]
  · change (c (ts.map (report C.size)).length:ℝ) = (T:ℝ)
    rw [List.length_map,hlast]
  · intro j
    have hj : j.val < ts.length + 1 := by simpa using j.isLt
    unfold accepts at hs
    obtain ⟨hu,hv'⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨hp,hb⟩ := Bool.and_eq_true_iff.mp hu
    have hc : b₁.time C.size x = 0 := by
      simpa using atClock_ok (of_decide_eq_true hp).1 hb hx
    split at hv'
    · contradiction
    rename_i u hfold
    exact safe_transfer H (guarded_ok hl hn (dynamics H) hx (s₀:=⟨b₁,ts⟩)
      (start H hc hq hv) hfold (hguard ⟨j.val,hj⟩))
  intro i
  have ht := (hh.bounds i).1
  rw [from_map] at ht
  obtain ⟨ha,hb⟩ := hbox (Fin.cast (List.length_map (f:=report C.size)) i)
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr ha).trans_lt ht.1,
    ht.2.trans_le ((Rat.cast_le (K:=ℝ)).mpr hb)⟩

/-- Additional finite tests upgrade the list of local minima to a count
of the connected components of the union over all three pairs. -/
theorem episodes (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (H : MaximalFlight M Q V D F) (hx : |x| ≤ 1)
    (hq : ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ)) (hv : ‖V-b₁.rate x‖ ≤ (b₁.ev:ℝ))
    (hs : accepts C b₁ ts T ws = true)
    (hw : divides C.size b₁.clock ts T (ws.map (band C.size)) c = true) :
    Icc (0:ℝ) T ⊆ D ∧
    (∀ t ∈ Icc (0:ℝ) T, Apart (F t) C.away ∧ Sundman.ordinary (F t)) ∧
    Set.ncard ((connectedComponentIn (CloseTimes F 0 T)) '' CloseTimes F 0 T) = ts.length ∧
    ∃ τ, Listing C.size F x 0 T ts τ ∧
      Episodes F 0 T (ts.map (report C.size)) (timesAt C.size ts τ) := by
  obtain ⟨hd,ha,τ,he⟩ := physical hl hn H hx hq hv hs
  have h := (windows hl hn H hx hq hv hs hw hd he).episodes
  exact ⟨hd,ha,by simpa using h.card,τ,he,h⟩

end Ribbon

end Newton

end ThreeBody.Space
