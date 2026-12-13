module

public import ThreeBody.FocusPair

/-! # Strict order for each choice of middle body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill
variable {j : Middle} {v w : Triple}

/-- Fraction of the span taken by the first gap in the cyclic order
that puts the specified label in the middle. -/
def spacing (j : Middle) (s : Triple) :=
  match j with
  | .one => s.2.2 / s.2.1
  | .two => s.1 / s.2.2
  | .three => s.2.1 / s.1

lemma spacing_scale (j : Middle) (s : Triple) (hr : 0 < r) :
    spacing j (r • s) = spacing j s := by
  cases j <;> simp only [spacing,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_div_mul_left _ _ hr.ne']

lemma between_scale (hs : between j s) (r : ℝ) : between j (r • s) := by
  cases j <;> simp only [between,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_add] at hs ⊢ <;>
    rw [hs]

lemma has_middle (hl : OnLine s) : ∃ j, between j s := by
  rcases hl with h|h|h
  · exact ⟨.two,h⟩
  · exact ⟨.one,h⟩
  exact ⟨.three,h⟩

theorem FocusPair.comparison (A : Axes E) (H : FocusPair E M h s u) (G : FocusPair E M h v w)
    (hs : between j s) (hv : between j v) :
    (spacing j s < spacing j v → spacing j u < spacing j w) ∧
    (spacing j u = spacing j w → s = v) := by
  cases j with
  | two => exact H.compare_two A G hs hv
  | three =>
    have hk := H.rotate.compare_two A G.rotate hs hv
    exact ⟨hk.1,fun h => congrArg (fun u => Relabel.cycle (Relabel.cycle u)) (hk.2 h)⟩
  | one =>
    have ha : between .two (Relabel.cycle (Relabel.cycle s)) :=
      (add_comm _ _).trans (show s.1+s.2.2 = s.2.1 from hs)
    have hb : between .two (Relabel.cycle (Relabel.cycle v)) :=
      (add_comm _ _).trans (show v.1+v.2.2 = v.2.1 from hv)
    have hk := H.rotate.rotate.compare_two A G.rotate.rotate ha hb
    exact ⟨hk.1,fun h => congrArg Relabel.cycle (hk.2 h)⟩

theorem boundary_order (hh : 0 < h) (x y : graph A M h)
    (hx : finish x ∈ outline E M h) (hy : finish y ∈ outline E M h)
    (hi : between j (finish x)) (hj : between j (finish y)) :
    (spacing j (source x) < spacing j (source y) → spacing j (finish x) < spacing j (finish y)) ∧
    (spacing j (finish x) = spacing j (finish y) → x = y) := by
  rw [outline_eq A M hh] at hx hy
  have hp := (added_ordinary hh x (fun hs => hx.2 ((interior_iff hh x).mpr hs))).1
  have hq := (added_ordinary hh y (fun hs => hy.2 ((interior_iff hh y).mpr hs))).1
  have h₁ := (order_kept hh x ((frontier_iff hh x).mp hx) j).mpr hi
  have h₂ := (order_kept hh y ((frontier_iff hh y).mp hy) j).mpr hj
  have hu := (focus_pair hh x hp).comparison A (focus_pair hh y hq) h₁ h₂
  exact ⟨hu.1,fun he => (source_embedding A M hh).injective (hu.2 he)⟩

theorem spacing_injective (A : Axes E) (hh : 0 < h) (hu : u ∈ outline E M h)
    (hv : v ∈ outline E M h) (hi : between j u) (hj : between j v)
    (he : spacing j u = spacing j v) : u = v := by
  have hl := hu
  have hr := hv
  rw [outline_eq A M hh] at hl hr
  obtain ⟨x,rfl⟩ := (show u ∈ range (finish : graph A M h → Triple) by rw [finishes A M hh]; exact hl.1)
  obtain ⟨y,rfl⟩ := (show v ∈ range (finish : graph A M h → Triple) by rw [finishes A M hh]; exact hr.1)
  exact congrArg finish ((boundary_order hh x y hu hv hi hj).2 he)

end Edge

end ThreeBody.Release
