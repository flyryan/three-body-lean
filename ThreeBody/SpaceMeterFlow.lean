module

public import ThreeBody.SpaceMeterForce
public import ThreeBody.SpaceMeterLarge

/-! # Displacement and velocity control over one interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

lemma initial (H : Run M e z) (hb : 0 < b) (hs : b ≤ barrier (globe M e z s)) :
    let v := globe M e z s
    ∃ i : Fin 3, b/4 ≤ edge (i+1) v ∧ b/4 ≤ edge (i+2) v ∧
      strength M b ≤ ‖root i (sphereField M e v)‖ + 57*fieldWeight M e*‖root i v‖ := by
  rw [globe_eval] at hs ⊢
  have hv := H.valid (access M e z s)
  obtain ⟨i,hj,hk⟩ := far_edges hv hs
  exact ⟨i,hj,hk,(strength_le M hb hs (hs.trans (barrier_le_height _ _)) hj hk).trans
    (packed_balance hv _ i)⟩

lemma movement (H : Run M e z) (hx : x ∈ Icc s (s+t)) :
    ‖globe M e z x - globe M e z s‖ ≤ 51*fieldWeight M e*t := by
  have h₀ : s ∈ Icc s (s+t) := ⟨le_rfl,hx.1.trans hx.2⟩
  have hn : ‖x-s‖ ≤ t := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith only [hx.2]
  have hp := fieldWeight_pos M e
  exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (H.globe_deriv a).hasDerivWithinAt)
    (fun a _ => field_bound M e (globe_bound M e z a)) (convex_Icc _ _) h₀ hx).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))

lemma keep_edge (H : Run M e z) (hr : t ≤ radius M e b)
    {i : Fin 3} (hi : b/4 ≤ edge i (globe M e z s)) (hx : x ∈ Icc s (s+t)) :
    b/8 ≤ edge i (globe M e z x) := by
  have h₀ := edge_change i (globe_bound M e z s) (globe_bound M e z x)
  rw [norm_sub_rev] at h₀
  linarith only [(abs_le.mp h₀).2,hi,movement H hx,radius_large hr,
    norm_nonneg (globe M e z x - globe M e z s)]

lemma rate_budget (hP : 0 < P) (hL : 0 < L) (ht : 0 < t)
    (hr : 131072*(P+L)^2*t ≤ L) :
    486*P*(51*P*t) ≤ L/4 ∧ 57*P*(L/16*t+51*P*t) ≤ L/2 := by
  have h₀ : 0 ≤ P^2*t := by positivity
  have h₁ : 0 ≤ L*P*t := by positivity
  have h₂ : 0 ≤ L^2*t := by positivity
  constructor <;> linarith only [hr,h₀,h₁,h₂]

lemma field_change (H : Run M e z) (i : Fin 3) (hx : x ∈ Icc s (s+t)) :
    ‖root i (sphereField M e (globe M e z x)) - root i (sphereField M e (globe M e z s))‖ ≤
      486*fieldWeight M e*(51*fieldWeight M e*t) := by
  have hp := fieldWeight_pos M e
  exact (root_change i _ _).trans ((sphereField_lip (globe_bound M e z x)
    (globe_bound M e z s)).trans (mul_le_mul_of_nonneg_left (movement H hx) (by positivity)))

lemma clock_rate {u : ℝ → Sphere} (h : HasDerivAt u (sphereField M e (u s)) s)
    (hp : 0 < (u s).2.2) :
    HasDerivAt (fun x => stamp (u x)) (ell (u s) / (u s).2.2) s := by
  have ht : HasDerivAt (fun x => (u x).2.1) (sphereField M e (u s)).2.1 s := h.snd.fst
  have hh : HasDerivAt (fun x => (u x).2.2) (sphereField M e (u s)).2.2 s := h.snd.snd
  have h' := (hh.inv hp.ne').mul ht
  convert h' using 1
  · rfl
  simp only [sphereField,Pi.inv_apply]
  field_simp
  ring

end Meter

end ThreeBody.Space
