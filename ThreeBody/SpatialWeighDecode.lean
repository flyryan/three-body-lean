module

public import ThreeBody.SpatialWeighInverse

/-! # Recovering the three gravitational parameters from six numbers at rest -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


/-- Order distances AB, BC, CA. The outputs are in body order A, B, C. -/
def decode (r w : ℝ × ℝ × ℝ) :=
  let A := r.1^2
  let B := r.2.1^2
  let C := r.2.2^2
  (solve B C A w.2.1 w.2.2 w.1,
   solve C A B w.2.2 w.1 w.2.1,
   solve A B C w.1 w.2.1 w.2.2)

def release (r α : ℝ × ℝ × ℝ) :=
  decode r (r.1*α.1,r.2.1*α.2.1,r.2.2*α.2.2)

lemma area_cycle (A B C : ℝ) : area A B C = area B C A := by unfold area; ring

theorem formula (H : MaximalFlight M P V D f) (hs : Strict P) (hn : ¬Equilateral P) :
    decode (distances P) (corrected V f) = Parameters M := by
  obtain ⟨ha,hb,hc⟩ := (ordinary_edges _).mp hs.ordinary
  have A : 0 < ‖a P‖^2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have B : 0 < ‖b P‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have C : 0 < ‖c P‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have s := hs.area_pos
  have u := weight_pos A B C hn
  have h := inverse s u (scaled_sum M)
  have h₀ := scaled_sum M
  rw [area_cycle] at s
  rw [rotate] at u
  have h₁ := inverse s u (show Sides.total M = oppositeB M + oppositeC M + oppositeA M
    by rw [h₀]; ring)
  rw [area_cycle] at s
  rw [rotate] at u
  have h₂ := inverse s u (show Sides.total M = oppositeC M + oppositeA M + oppositeB M
    by rw [h₀]; ring)
  rw [forward H hs.ordinary]
  exact Prod.ext h₁ (Prod.ext h₂ h)

/-- This expression contains only the initial lengths and their second
time derivatives. Neither total mass nor energy appears as input. -/
theorem six_formula (H : MaximalFlight M P 0 D f) (hs : Strict P) (hn : ¬Equilateral P) :
    release (distances P) (Acceleration f) = Parameters M := by
  have he := formula H hs hn
  rw [corrected,at_rest H hs.ordinary] at he
  simpa only [release,a,b,c,Prod.fst_zero,Prod.snd_zero,sub_zero,norm_zero,zero_pow
    (by decide : (2:ℕ) ≠ 0)] using he

end ThreeBody.Space.Weighing
