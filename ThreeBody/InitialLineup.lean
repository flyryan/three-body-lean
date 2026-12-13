module

public import ThreeBody.TravelContact
public import ThreeBody.LineByEnergy

/-! # The first lineup from starting data alone at negative energy and zero angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h : ℝ} {Z : State E}

theorem negative_bounded (hn : NoSpin M Z.1 Z.2) (hh : 0 < h)
    (he : M.energyOf Z.1 Z.2 = -h) : BddAbove (durations M Z) := by
  refine ⟨spanBound M h,?_⟩
  rintro t ⟨ht,z,hz,H⟩
  exact ((to_stretch H ht).span_lt (by rw [hz];exact hn) hh (by rw [hz];exact he)).le

/-- The unique trajectory is determined on the full closed interval for
positions and the half-open interval for velocities. All three kinds of
terminal lineup are allowed. No trajectory or nonsingularity promise is input. -/
theorem lineup_from_data [CompleteSpace E] (M : Masses) (hq : triangle Q)
    (hn : NoSpin M Q V) (hh : 0 < h) (he : M.energyOf Q V = -h) :
    ∃ (T : ℝ) (q v : ℝ → Bodies E), q 0 = Q ∧ v 0 = V ∧ Alignment M T q v ∧
      T < spanBound M h ∧
      ∀ (S : ℝ) (p w : ℝ → Bodies E), p 0 = Q → w 0 = V → Alignment M S p w →
        T = S ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Ico 0 T) := by
  obtain ⟨q,v,h₀,H⟩ := first_alignment M (Z := (Q,V)) hq hn (negative_bounded (Z := (Q,V)) hn hh he)
  have h₁ : q 0 = Q := congrArg Prod.fst h₀
  have h₂ : v 0 = V := congrArg Prod.snd h₀
  refine ⟨_,q,v,h₁,h₂,H,H.span_lt (by rwa [h₁,h₂]) hh (by rwa [h₁,h₂]),?_⟩
  intro S p w hp hw G
  exact H.unique G (by simp only [phase,h₁,h₂,hp,hw])

theorem lineup_before_limit [CompleteSpace E] (M : Masses) (hq : triangle Q)
    (hn : NoSpin M Q V) (hh : 0 < h) (he : M.energyOf Q V = -h) :
    untilLine M (Q,V) < spanBound M h := by
  obtain ⟨T,q,v,hq',hv',H,ht,_⟩ := lineup_from_data M hq hn hh he
  rw [H.end_time,hq',hv'] at ht
  exact ht

end ThreeBody.Release
