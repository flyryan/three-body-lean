module

public import ThreeBody.SpaceFlyoutLiterals

/-! # Linear escape and recurrent collisions for a half-line of speeds -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
namespace ThreeSpeeds
open Enclosures

theorem collisions (A : MaximalFlight system points (speeds k) D f)
    (hk : 2/3 ≤ k) : ¬ Detection.Hyperbolic system D f := by
  rintro ⟨T,a,B,c,h,_,_⟩
  obtain ⟨u,hu,he⟩ := repeated A hk (le_max_right T 0)
  have hz := h.lower.trans_le (h.pairBounds u ((le_max_left T 0).trans hu.1.le)).1
  simp [pair,he] at hz

theorem excluded (q : ℚ) (hq : 2/3 ≤ q) (n : ℕ) :
    Detect.step (input q) n = false := by
  by_contra! hb
  obtain ⟨hp,hg⟩ := Detect.step_sound (Bool.eq_true_of_not_eq_false hb)
  obtain ⟨D,f,hf⟩ := (input q).flight hp
  have h := hg D f hf
  rw [masses_eq] at h
  exact collisions ((physical_iff q hp).mp hf) (by simpa using (Rat.cast_le (K:=ℝ)).mpr hq) h

theorem nonnegative (q : ℚ) (hq : 1 ≤ q) (n : ℕ) :
    Depart.step (input q) n = false := by
  by_contra! hb
  obtain ⟨hp,hg⟩ := Depart.step_sound (Bool.eq_true_of_not_eq_false hb)
  obtain ⟨D,f,hf⟩ := (input q).flight hp
  have h := (hg D f hf).1
  rw [masses_eq,Enclosures.fromTrio_ok,Enclosures.fromTrio_ok,x_eq,v_eq,energy] at h
  have hn : (1:ℝ) ≤ q := by simpa using (Rat.cast_le (K:=ℝ)).mpr hq
  linarith only [h,pow_le_pow_left₀ zero_le_one hn 2]

/-- The new search accepts this full rational half-line. -/
theorem all_inputs (q : ℚ) (hq : 2/3 ≤ q) :
    (∃ n, Enclosures.Partition.step (input q) n = true) ∧
    (∀ n, Detect.step (input q) n = false) ∧
    (1 ≤ q → ∀ n, Depart.step (input q) n = false) := by
  obtain ⟨D,f,A⟩ := spatial system points (speeds q) ordinary
  have hh := (physical_iff (D:=D) (f:=f) q (valid q)).mpr A
  obtain ⟨_,_,i⟩ := (opened A (by simpa using (Rat.cast_le (K:=ℝ)).mpr hq)).departure (Ejection.journey A) A.flight.origin
  exact ⟨(Enclosures.Partition.detects _ hh).mp i.outcome,excluded q hq,nonnegative q⟩

theorem at_contacts {z : ℝ → Phase} (H : Start system points (speeds k) z)
    (hk : 2/3 ≤ k) (hs : 0 ≤ s) :
    ∃ u, clock system (system.energyOf points (speeds k)) z u ∈ Ioo s (s+15/4) ∧
      r₂ (z u) = 0 ∧ Report system (system.energyOf points (speeds k)) (z u) := by
  have A := H.maximal ordinary
  obtain ⟨t,ht,hx⟩ := repeated A hk hs
  have hu := permanent A hk (hs.trans ht.1.le)
  obtain ⟨u,rfl⟩ := hu.1
  refine ⟨u,ht,?_,?_⟩
  · simp only [solution,path,H.motion.point,shiftBy,Prod.snd_add,Prod.fst_add,diag,
      add_left_inj] at hx
    rw [←(gap_norms (H.motion.valid u)).2.1,hx,sub_self,norm_zero]
  rw [clock_signal H.motion (system.center points) (system.center (speeds k))]
  exact hu.2.2.2.2

/-- At all three signs of the total energy the pair keeps returning
to collision while A recedes at a quantified linear speed. -/
theorem family (hk : 2/3 ≤ k) :
    ∃ D f, MaximalFlight system points (speeds k) D f ∧
      system.energyOf points (speeds k) = (k^2-1)/3 ∧
      (∀ t ≥ 0, t ∈ D ∧ innerRadius (f t) < 201/200 ∧
        24 + 9/10*k*t ≤ rho system f t ∧ 4599/200 + 9/10*k*t ≤ separation (f t)) ∧
      ∀ s ≥ 0, ∃ u ∈ Ioo s (s+15/4), (f u).2.1 = (f u).2.2 ∧
        Signal system (system.energyOf points (speeds k)) f u := by
  obtain ⟨D,f,A⟩ := spatial system points (speeds k) ordinary
  refine ⟨D,f,A,energy k,?_,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := permanent A hk ht
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro s hs
  obtain ⟨t,ht,hc⟩ := repeated A hk hs
  exact ⟨t,ht,hc,(permanent A hk (hs.trans ht.1.le)).2.2.2.2⟩

end ThreeSpeeds

end BoundedPair
end Tidal

end ThreeBody.Space
