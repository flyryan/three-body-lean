module

public import ThreeBody.SpatialAverageTorque

/-! # Uniform comparison along a periodic curve -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (turn Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

/-- Let a point range over a compact set, with no requirement that it
converge to any single point. -/
lemma compact_error {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {p : ℝ → A} {q : ℝ → B} {a : A} {c : C} {F : A × B → C}
    (hp : Tendsto p atTop (𝓝 a)) (hq : IsCompact (range q))
    (hF : ∀ b, ContinuousAt F (a,b)) (he : ∀ b, F (a,b) = c) :
    Tendsto (fun t => F (p t,q t)) atTop (𝓝 c) := by
  apply tendsto_def.mpr
  intro s hs
  have hsub : ({a} : Set A) ×ˢ range q ⊆ interior (F ⁻¹' s) := by
    rintro ⟨x,b⟩ ⟨hx,_⟩
    obtain rfl : x = a := hx
    exact mem_interior_iff_mem_nhds.mpr ((hF b) (by rw [he];exact hs))
  obtain ⟨U,V,hu,_,ha,hb,hh⟩ := generalized_tube_lemma isCompact_singleton hq isOpen_interior hsub
  filter_upwards [hp (hu.mem_nhds (ha (mem_singleton a)))] with t ht
  change (p t,q t) ∈ F ⁻¹' s
  apply interior_subset
  apply hh
  exact ⟨ht,hb (mem_range_self t)⟩

lemma cross_cont : Continuous (fun z : E × E => moment z.1 z.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (g:=WithLp.toLp 2) (f:=fun z : E × E => (moment z.1 z.2).ofLp) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp [moment] <;> fun_prop

lemma bilinear {X : Type} [TopologicalSpace X] {a : X} {p q : X → E}
    (hp : ContinuousAt p a) (hq : ContinuousAt q a) :
    ContinuousAt (fun t => moment (p t) (q t)) a :=
  cross_cont.continuousAt.comp (hp.prodMk_nhds hq)

end Tidal.Average

end ThreeBody.Space
