module

public import ThreeBody.SpatialTuneDates

/-! # The close passes occur on the negative radius axis -/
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

lemma negative_cos {z : ℝ} (hz : 0 ≤ z) (h : cos z = -1) :
    ∃ n, z = phaseMark n := by
  have h₁ : cos (z-π) = 1 := by rw [cos_sub_pi,h,neg_neg]
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp h₁
  have hn' : 0 ≤ n := by
    by_contra! e
    have hy : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    linarith only [hz,hn,mul_le_mul_of_nonneg_right hy pi_pos.le,pi_pos]
  refine ⟨n.toNat,?_⟩
  rw [phaseMark,←Int.cast_natCast,Int.toNat_of_nonneg hn']
  exact (sub_eq_iff_eq_add.mp hn.symm)

lemma deep_iff (hs : 0 ≤ s) :
    cos (H.angle s) = -1 ↔ ∃ n, s = H.tick n := by
  constructor
  · intro hc
    have hx : 0 ≤ H.angle s := H.angle_zero.ge.trans
      (H.progressing.monotoneOn (mem_Ici.mpr le_rfl) hs hs)
    obtain ⟨n,hn⟩ := negative_cos hx hc
    exact ⟨n,H.only hs hn⟩
  rintro ⟨n,rfl⟩
  rw [H.mark,phaseMark,cos_nat_mul_two_pi_add_pi]

lemma v_zero (n : ℕ) : H.radial (H.tick n) = 0 := by
  have hu : sin ((n:ℝ)*(2*π)+π) = 0 := by
    have hv := sin_sq_add_cos_sq ((n:ℝ)*(2*π)+π)
    rw [cos_nat_mul_two_pi_add_pi] at hv
    exact sq_eq_zero_iff.mp (by linarith only [hv])
  rw [(H.identity (H.tick_nonneg n)).2,H.mark,phaseMark,hu,neg_zero,mul_zero]

lemma large (hs : 0 ≤ s) : 4/5 ≤ H.amplitudeAt s := by
  apply (sq_le_sq₀ (by norm_num) (H.amp_pos hs).le).mp
  rw [H.amp_squared hs]
  exact le_trans (by norm_num : (4/5:ℝ)^2 ≤ 3/4) (H.amplitude hs).1

lemma close (n : ℕ) : H.radius (H.tick n) ≤ 1/10 := by
  have he := (H.identity (H.tick_nonneg n)).1
  rw [H.mark,phaseMark,cos_nat_mul_two_pi_add_pi,line] at he
  linarith only [he,H.large (H.tick_nonneg n)]

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
