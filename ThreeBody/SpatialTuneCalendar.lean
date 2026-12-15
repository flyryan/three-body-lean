module

public import ThreeBody.SpatialTuneWindow

/-! # Calibrating the cycle count against the limiting Kepler phase -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

variable {n m : ℕ} {P : ℝ → ℝ} {ω : ℝ}

lemma no_gap (hl : H.date n < t) (hu : t < H.date (n+1))
    (hm : IsLocalMin (lengthAt H.f) t) : False := by
  obtain ⟨j,rfl⟩ := (H.all_dates ((H.date_pos n).trans hl)).mp hm
  have hn := H.dates.lt_iff_lt.mp hl
  have hj := H.dates.lt_iff_lt.mp hu
  omega

lemma interval_step (g : RadialPhase.Schedule H.f a ω θ P T b)
    (hn : T ≤ H.date n) :
    P (H.date (n+1)) = P (H.date n) + 2*π := by
  have hd := H.dates (Nat.lt_succ_self n)
  have hu := hn.trans hd.le
  obtain ⟨i,hi⟩ := (g.minima _ hn).mp (H.physical_low _).minimum
  obtain ⟨j,hj⟩ := (g.minima _ hu).mp (H.physical_low _).minimum
  have hm := g.increasing (show H.date n ∈ Ici T from hn) hu hd
  rw [←hi,←hj] at hm ⊢
  have hij : i < j := by
    have hx := (mul_lt_mul_iff_left₀ (by positivity : 0 < 2*π)).mp hm
    exact_mod_cast hx
  have he : j = i+1 := by
    by_contra h
    have hc := g.continuous.mono
      (show Icc (H.date n) (H.date (n+1)) ⊆ Ici T from
        fun _ ht => hn.trans ht.1)
    have hg : ((i+1 : ℤ):ℝ) * (2*π) ∈ Ioo (P (H.date n)) (P (H.date (n+1))) := by
      rw [←hi,←hj]
      have hz : i+1 < j := by omega
      constructor
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : i < i+1)) (by positivity)
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hz) (by positivity)
    obtain ⟨t,ht,hg'⟩ := intermediate_value_Ioo hd.le hc hg
    exact H.no_gap ht.1 ht.2 ((g.minima t (hn.trans ht.1.le)).mpr ⟨i+1,hg'.symm⟩)
  rw [he,Int.cast_add,Int.cast_one]
  ring

lemma phase_shift (g : RadialPhase.Schedule H.f a ω θ P T b) :
    ∃ L, ∀ᶠ n : ℕ in atTop, P (H.date n) = ((n:ℝ)+1)*(2*π) + L := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (H.increasing_time.eventually (eventually_ge_atTop T))
  refine ⟨P (H.date m) - ((m:ℝ)+1)*(2*π),eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    rw [H.interval_step g (hm n hn),ih,Nat.cast_add,Nat.cast_one]
    ring

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
