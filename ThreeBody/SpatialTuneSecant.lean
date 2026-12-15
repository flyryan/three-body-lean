module

public import ThreeBody.SpatialTuneTransfer

/-! # An estimate uniform over all passes and all pairs of launches -/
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

variable (F : Sweep p k) (G : Sweep q l) {δ : ℝ}

lemma swap (a b c d : ℝ) : |(a-b)-(c-d)| = |(b-a)-(d-c)| := by
  rw [←abs_neg,neg_sub]
  congr 1
  ring

lemma compare_aux (n : ℕ) (hd : 0 < δ)
    (hk : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    |(F.reading n - G.reading n) - (k-l)| ≤ δ/128 ∧
    |(F.reading n - G.reading n) - (target p k - target q l)| ≤ 4*δ/widthAt n := by
  rcases le_total q p with h|h
  · exact (match_pair F G h hd hk hp).estimate n
  rw [swap (F.reading n) (G.reading n) k l,
    swap (F.reading n) (G.reading n) (target p k) (target q l)]
  exact (match_pair G F h hd ((abs_sub_comm l k).trans_le hk)
    ((abs_sub_comm q p).trans_le hp)).estimate n

theorem compare (n : ℕ) (hk : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    |(F.reading n - G.reading n) - (k-l)| ≤ δ/128 ∧
    |(F.reading n - G.reading n) - (target p k - target q l)| ≤ 4*δ/widthAt n := by
  have ht : Tendsto (fun u : ℝ => u) (𝓝[>] δ) (𝓝 δ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ u in 𝓝[>] δ,
      |(F.reading n - G.reading n) - (k-l)| ≤ u/128 ∧
      |(F.reading n - G.reading n) - (target p k - target q l)| ≤ 4*u/widthAt n := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hd : δ < u := hu
    exact F.compare_aux G n (((abs_nonneg _).trans hk).trans_lt hd)
      (hk.trans hd.le) (by linarith only [hp,hd])
  exact ⟨ge_of_tendsto (ht.div_const 128) (he.mono fun _ h => h.1),
    ge_of_tendsto ((ht.const_mul 4).div_const (widthAt n)) (he.mono fun _ h => h.2)⟩

lemma identical (F G : Sweep p k) (n : ℕ) : F.reading n = G.reading n := by
  have h := (F.compare G n (δ:=0) (by simp) (by simp)).1
  rw [sub_self,sub_zero,zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
