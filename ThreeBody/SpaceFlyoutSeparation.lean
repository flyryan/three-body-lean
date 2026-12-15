module

public import ThreeBody.SpaceFlyoutInfinite
public import ThreeBody.SpaceFlyoutFirstTry

/-! # A closed example distinguishing the two escape searches -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Recurrent
open Enclosures

def input : Enclosures.Problem :=
  ⟨1,1,1,1,(![24,0,0],![-1/2,0,0],![1/2,0,0]),
    (![1,0,0],![0,0,0],![0,0,0])⟩

theorem valid : input.Valid := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Direct kernel computation after an equality-preserving rewrite
of the reciprocal. No numerical hypothesis is used. -/
theorem launch : Depart.launch input 32 = true := by
  rw [Depart.launch,dite_eq_left valid,Depart.initial]
  simp only [memo_eq,System.energy,System.spread,System.weighted,System.binding,
    System.potential,Number.quotient,Depart.recip_ready]
  decide +kernel

lemma masses_eq (h : input.Valid) : (input.system h).physical = system := by
  simp [System.physical,Problem.system,system,input]

lemma x_eq : Search.realize input.X = startPos := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [Search.realize,Search.point,startPos,Line.pt,input]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [Search.realize,Search.point,startPos,Line.pt,input]

lemma v_eq : Search.realize input.V = startVel := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [Search.realize,Search.point,startVel,Line.pt,input]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [Search.realize,Search.point,startVel,Line.pt,input]

lemma physical_iff (h : input.Valid) :
    input.Flight h D f ↔ MaximalFlight system startPos startVel D f := by
  rw [Problem.Flight,masses_eq,x_eq,v_eq]

lemma escapes (A : MaximalFlight system startPos startVel D f) :
    Ejected D f := by
  obtain ⟨hp,hs⟩ := Depart.launch_sound launch
  exact (hs D f ((physical_iff hp).mpr A)).2

theorem no_floor (A : MaximalFlight system startPos startVel D f) :
    ¬ Detection.Hyperbolic system D f := by
  rintro ⟨T,a,B,c,h,_,_⟩
  obtain ⟨u,hu,he⟩ := contacts A (le_max_right T 0)
  have hz := h.lower.trans_le (h.pairBounds u ((le_max_left T 0).trans hu.1.le)).1
  simp [pair,he] at hz

/-- The search with a positive minimum separation cannot succeed
at *any* stage for this input. -/
theorem excluded (n : ℕ) : Detect.step input n = false := by
  by_contra! hb
  obtain ⟨hp,hg⟩ := Detect.step_sound (Bool.eq_true_of_not_eq_false hb)
  obtain ⟨D,f,hf⟩ := input.flight hp
  have h := hg D f hf
  rw [masses_eq] at h
  exact no_floor ((physical_iff hp).mp hf) h

end Recurrent

end Ejection
end Tidal

end ThreeBody.Space
