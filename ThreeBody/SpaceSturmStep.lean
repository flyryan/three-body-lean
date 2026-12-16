module

public import ThreeBody.SpaceSturmRoot
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Summing the finitely many jumps of a locally constant trace. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

def accumulated (S : Finset ℝ) (g : ℝ → ℤ) (x : ℝ) :=
  ∑ t ∈ S, if t≤x then g t else 0

lemma upper_trace (S : Finset ℝ) (g : ℝ → ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, accumulated S g y=accumulated S g x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ S, x<t → y<t := by
    rw [eventually_all_finset]
    intro t _
    by_cases h : x<t
    · exact (eventually_lt_nhds h).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ ht => (h ht).elim
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with y hy hs
  apply Finset.sum_congr rfl
  intro t ht
  rcases le_or_gt t x with hx|hx
  · rw [ite_eq_left hx,ite_eq_left (hx.trans (le_of_lt hs))]
  rw [ite_eq_right hx.not_ge,ite_eq_right (hy t ht hx).not_ge]

lemma lower_trace (S : Finset ℝ) (g : ℝ → ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x,
      accumulated S g x-accumulated S g y=if x∈S then g x else 0 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ S, t<x → t<y := by
    rw [eventually_all_finset]
    intro t _
    by_cases h : t<x
    · exact (eventually_gt_nhds h).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ ht => (h ht).elim
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with y hy hs
  have hh : y<x := hs
  unfold accumulated
  rw [←Finset.sum_sub_distrib,←Finset.sum_ite_eq' S x g]
  apply Finset.sum_congr rfl
  intro t ht
  rcases lt_trichotomy t x with hx|rfl|hx
  · rw [ite_eq_left hx.le,ite_eq_left (hy t ht hx).le,ite_eq_right hx.ne,sub_self]
  · simp [hh.not_ge]
  simp [hx.not_ge,(hh.trans hx).not_ge,hx.ne']

theorem total_jump (S : Finset ℝ) (g f : ℝ → ℤ) (a b : ℤ)
    (hr : ∀ x, ∀ᶠ y in 𝓝[>] x, f y=f x)
    (hl : ∀ x, ∀ᶠ y in 𝓝[<] x, f x-f y=if x∈S then g x else 0)
    (ht : ∀ᶠ x in atTop, f x=b) (hb : ∀ᶠ x in atBot, f x=a) :
    b-a=∑ t ∈ S, g t := by
  have h : IsLocallyConstant (fun x => f x-accumulated S g x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hu := (eventually_nhdsWithin_iff.mp (hr x))
    have hd := (eventually_nhdsWithin_iff.mp (hl x))
    filter_upwards [hu,hd,eventually_nhdsWithin_iff.mp (upper_trace S g x),
      eventually_nhdsWithin_iff.mp (lower_trace S g x)] with y ha hc he hf
    rcases lt_trichotomy y x with hy|rfl|hy
    · linarith only [hc hy,hf hy]
    · rfl
    rw [ha hy,he hy]
  have hv : ∀ᶠ y in atTop, ∀ t∈S, t≤y :=
    (eventually_all_finset S).mpr fun t _ => eventually_ge_atTop t
  have hw : ∀ᶠ y in atBot, ∀ t∈S, y<t :=
    (eventually_all_finset S).mpr fun t _ => eventually_lt_atBot t
  obtain ⟨x,hx,h₁⟩ := (ht.and hv).exists
  obtain ⟨y,hy,h₂⟩ := (hb.and hw).exists
  have hem := IsLocallyConstant.iff_is_const.mp h x y
  have h₃ : accumulated S g x=∑ t ∈ S,g t := by
    exact Finset.sum_congr rfl (fun t ht => ite_eq_left (h₁ t ht))
  have h₄ : accumulated S g y=0 := by
    exact Finset.sum_eq_zero (fun t ht => ite_eq_right (h₂ t ht).not_ge)
  change f x-accumulated S g x=f y-accumulated S g y at hem
  rw [hx,hy,h₃,h₄] at hem
  linarith

end ThreeBody.Space.RootSigns
