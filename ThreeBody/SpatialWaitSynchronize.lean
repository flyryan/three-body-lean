module

public import ThreeBody.SpatialWaitWitness

/-! # Uniform comparison with the limiting period for launches that hit the target -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {A P : ℝ}

lemma offsets (g : Laws H c) :
    ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^2*(H.contact i-H.tuned) ≤ 2*c :=
  (g.offset.eventually (gt_mem_nhds (show c < 2*c by linarith only [g.positive]))).mono
    fun _ h => h.le

lemma candidate (g : Laws H c) {i : ℕ} (hh : 0 < h) (hh' : h ≤ 1)
    (hn : ((i:ℝ)+1)^2*(H.contact i-H.tuned) ≤ 2*c)
    (ht : h*((i:ℝ)+1) ≤ A) (hk : k ∈ hit φ i (level H c h)) :
    |H.tuned-k| ≤ (3*c*A^2+2*c)/((i:ℝ)+1)^2 := by
  have hp := pow_le_pow_left₀ (by positivity) ht 2
  have hc := g.positive
  have hl : h^3*((i:ℝ)+1)^2 ≤ A^2 := by
    calc
      _ = h*(h*((i:ℝ)+1))^2 := by ring
      _ ≤ _ := (mul_le_of_le_one_left (sq_nonneg _) hh').trans hp
  have he := abs_sub_le H.tuned (H.contact i) k
  rw [abs_of_neg (sub_neg.mpr (H.above i)),abs_sub_comm (H.contact i)] at he
  rw [le_div_iff₀ (by positivity)]
  have hw := mul_le_mul_of_nonneg_right (he.trans
    (add_le_add_right (outer g hh hk) _)) (sq_nonneg ((i:ℝ)+1))
  linarith only [hw,hn,mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*c by positivity)]

def clockCost (H : Curve φ) (c A : ℝ) :=
  7500*slope (φ H.tuned)*(3*c*A^2+2*c)

lemma shared (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned) {i : ℕ}
    (hh : 0 < h) (hh' : h ≤ 1)
    (hn : ((i:ℝ)+1)^2*(H.contact i-H.tuned) ≤ 2*c)
    (ht : h*((i:ℝ)+1) ≤ A) (hk : k ∈ hit φ i (level H c h)) (G : Sweep (φ k) k) :
    |F.date i-G.date i| ≤ clockCost H c A := by
  have hc := g.positive
  refine (compare_date H F G i (by positivity) (candidate g hh hh' hn ht hk)).trans_eq ?_
  unfold clockCost
  have hn' : 0 < (i:ℝ)+1 := by positivity
  field_simp

/-- Uniform in all launches that meet the proposed distance at the i-th
minimum within a bounded multiple of the transition scale. -/
lemma synchronize (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun i : ℕ => F.date i/((i:ℝ)+1)) atTop (𝓝 P)) (A : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ h : ℝ, 0 < h → h ≤ 1 → h*((i:ℝ)+1) ≤ A →
      ∀ k ∈ hit φ i (level H c h), ∀ G : Sweep (φ k) k,
        (P-ε)*((i:ℝ)+1) < G.date i ∧ G.date i < (P+ε)*((i:ℝ)+1) := by
  have ht : Tendsto (fun i : ℕ => clockCost H c A/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun i : ℕ => show (i:ℝ) ≤ (i:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop)
  have ha := hf.sub ht
  have hb := hf.add ht
  rw [sub_zero] at ha
  rw [add_zero] at hb
  apply eventually_atTop.mp
  filter_upwards [offsets g,ha.eventually (lt_mem_nhds (sub_lt_self P he)),
    hb.eventually (gt_mem_nhds (lt_add_of_pos_right P he))] with i hn h₁ h₂
  intro h hh hh' hu k hk G
  have hi : 0 < (i:ℝ)+1 := by positivity
  rw [←sub_div,lt_div_iff₀ hi] at h₁
  rw [←add_div,div_lt_iff₀ hi] at h₂
  have he' := abs_le.mp (shared g F hh hh' hn hu hk G)
  constructor <;> linarith only [h₁,h₂,he'.1,he'.2]

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
