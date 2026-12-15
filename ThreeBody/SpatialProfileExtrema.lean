module

public import ThreeBody.SpatialProfileVisits

/-! # The first and last visits exist and obey two-sided estimates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable {p d e : ℝ} {f : ℝ → Triple3}
lemma reaches (h : Inner a b d δ f) (hδ : 0 < δ) (hx : x ∈ Icc (start a d) (finish a d)) :
    ∃ t ∈ visits b f, x ≤ √δ*t ∧ √δ*t ≤ x+10*√δ := by
  have ha : 0 ≤ x := (Real.sqrt_nonneg _).trans hx.1
  have hp := Real.sqrt_pos.mpr hδ
  have he := mul_div_cancel₀ x hp.ne'
  obtain ⟨s,hs,hu⟩ := h (x/√δ) (by positivity) (by rwa [he])
  have hr := mul_le_mul_of_nonneg_left hs.2 hp.le
  rw [mul_add,he] at hr
  exact ⟨s,⟨le_trans (by positivity) hs.1,hu.le⟩,(div_le_iff₀' hp).mp hs.1,
    by linarith only [hr]⟩

structure Ends (a b d e δ : ℝ) (f : ℝ → Triple3) : Prop where
  earliest : IsLeast (visits b f) (sInf (visits b f))
  latest : IsGreatest (visits b f) (sSup (visits b f))
  first : √δ*sInf (visits b f) ∈ Icc (start a e) (start a d+10*√δ)
  last : √δ*sSup (visits b f) ∈ Icc (finish a d) (finish a e)

lemma extrema (G : Sweep p k) (ha : 0 < a) (hd : 0 < d) (hd' : d < 1) (hδ : 0 < δ)
    (hi : Inner a b d δ G.f) (ho : Outer a b e δ G.f) : Ends a b d e δ G.f := by
  have he := (ordered ha hd hd').le
  have hp := Real.sqrt_pos.mpr hδ
  obtain ⟨r,hr,_,hr'⟩ := reaches hi hδ (left_mem_Icc.mpr he)
  obtain ⟨s,hs,hs',_⟩ := reaches hi hδ (right_mem_Icc.mpr he)
  have hn : (visits b G.f).Nonempty := ⟨r,hr⟩
  have hl : BddBelow (visits b G.f) := ⟨0,fun _ ht => ht.1⟩
  have hu : BddAbove (visits b G.f) :=
    ⟨finish a e/√δ,fun t ht => (le_div_iff₀' hp).mpr (ho t ht).2⟩
  have h₁ := (closed G b).csInf_mem hn hl
  have h₂ := (closed G b).csSup_mem hn hu
  exact ⟨⟨h₁,fun _ ht => csInf_le hl ht⟩,⟨h₂,fun _ ht => le_csSup hu ht⟩,
    ⟨(ho _ h₁).1,(mul_le_mul_of_nonneg_left (csInf_le hl hr) hp.le).trans hr'⟩,
    ⟨hs'.trans (mul_le_mul_of_nonneg_left (le_csSup hu hs) hp.le),(ho _ h₂).2⟩⟩

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
