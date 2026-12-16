module

public import ThreeBody.SpatialReadingEquivalence

/-! # No order below twelve works uniformly even at a fixed unequal mass triple -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
variable {q : ℝ → ℝ} {α β γ δ ε : ℝ} {A₁ A₂ : Imprint} {r₁ r₂ v₁ v₂ : ℝ}

open Ejection.Line (pt)
namespace Fork

lemma Case.eligible (j : Case M P V D f t (pt 1)) :
    Ambiguous.Eligible M P V D f t (pt 1) := by
  have h := j.site
  have hb := barrier h j.axis j.velocity
  have hh := j.energy
  rw [←hh] at h hb
  have he := contact_budget h.toSite hb.band (by
    linarith only [hb.binding,Endpoint.pair_pos M])
  have hl : 0 < dilationAt M f t := by
    rw [h.dilation]
    exact mul_pos (mul_pos (outer_pos M) hb.out) h.radius_pos
  have hv := h.speed_id j.maximal
  rw [h.inertia,h.expansion,j.axis,j.velocity,norm_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Real.norm_eq_abs] at hv
  simp only [mul_pow,sq_abs] at hv
  have hs : spinSquare M P V=0 := by linarith only [hv]
  rw [dilationAt] at hl
  refine ⟨h,?_,by linarith only [hl],Or.inl (Or.inl ?_)⟩
  · rw [j.axis,aspect,real_inner_self_eq_norm_sq]
    norm_num
  have hn : 0 < inertiaAt M f t := h.law.apart
  rw [hs,zero_add]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) he) hn) (by norm_num)

theorem eleven_short (M : Masses) (hm : M.m₂≠M.m₃) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
      Case M P V D f t (pt 1) ∧ Case M Q W F g t (-(pt 1)) ∧
      Ambiguous.Eligible M P V D f t (pt 1) ∧
      Jet 11 (inertiaAt M f) t (inertiaAt M g) t ∧
      ¬Jet 12 (inertiaAt M f) t (inertiaAt M g) t ∧
      ¬SameOrbit M M P V Q W D F f g := by
  filter_upwards [seven_short M hm] with t ht
  obtain ⟨P,V,Q,W,D,F,f,g,H,K,h₇,h₈,_,hd⟩ := ht
  have h := observation_orders H.maximal K.maximal H.site.here K.site.here
    ((labels_split f t).mpr (Or.inl H.site.zero))
  exact ⟨P,V,Q,W,D,F,f,g,H,K,H.eligible,h.2.1.mpr h₇,
    fun hj => h₈ (h.2.2.1.mp hj),hd⟩

end Fork

namespace Ambiguous

theorem twelve_iff {r : ℝ} (hr : 0<r) : UniformOrder r 12 ↔ r≤threshold := by
  constructor
  · intro h
    apply (thirteen_iff hr).mp
    intro M P V D f t d hm H j N Q W F g K
    exact DeterminesAt.raise (m:=13) (h hm H j) H j.here (by decide) K
  intro h M P V D f t d hm H j N Q W F g K
  have hs := (boundary hr).mpr h
  exact (j.event (Or.inl (hm.symm ▸ hs))).twelve H K

theorem below {r : ℝ} (hr : 0<r) (hn : n≤11) : ¬UniformOrder r n := by
  obtain ⟨M,_,_,hm,_,hh⟩ := masses_with hr (s:=1/2) (by norm_num) (by norm_num)
  obtain ⟨t,P,V,Q,W,D,F,f,g,H,K,j,hj,_,hd⟩ := (Fork.eleven_short M hh.ne').exists
  intro h
  exact hd ((h hm H.maximal j K.maximal).mp ⟨K.site.here,hj.mono hn⟩)

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
