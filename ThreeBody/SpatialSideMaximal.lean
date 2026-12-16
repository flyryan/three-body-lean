module

public import ThreeBody.SpatialSideRecord

/-! # Closing the maximal interval and distinguishing all orders from a whole history -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

lemma size_from_lengths (M : Masses) (e : distances P = distances Q) :
    M.spread P = M.spread Q := by
  simp only [distances,Prod.mk.injEq] at e
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
    norm_sub_rev P.2.2 P.1,norm_sub_rev Q.2.2 Q.1,e.1,e.2.1,e.2.2]

theorem maximal (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (he : ∀ n, Three n (observed f) (observed g)) : History D F f g := by
  have hh := complete_distances H K ho hp he
  have hd := Signal.same_interval H K (fun _ ht => size_from_lengths M (hh ht))
  exact ⟨hd,fun _ ht => hh ⟨ht,hd ▸ ht⟩⟩

theorem History.tests (h : History D F f g) (H : MaximalFlight M P V D f)
    (n : ℕ) : Observations n f g := by
  have hm := H.flight.isOpen.mem_nhds H.flight.origin
  have hh (u : ℝ × ℝ × ℝ → ℝ) :
      (fun t => u (distances (f t))) =ᶠ[𝓝 (0:ℝ)] fun t => u (distances (g t)) :=
    eventually_of_mem hm fun t ht => congrArg u (h.2 t ht)
  exact fun i _ => ⟨(hh Prod.fst).iteratedDeriv_eq i,
    (hh fun x => x.2.1).iteratedDeriv_eq i,(hh fun x => x.2.2).iteratedDeriv_eq i⟩

theorem History.scalar (h : History D F f g) (H : MaximalFlight M P V D f)
    (K : MaximalFlight M Q W F g) : Signal.SameRecord M M D F f g := by
  obtain ⟨rfl,h⟩ := h
  have he : EqOn (Tidal.LongRange.inertiaAt M f) (Tidal.LongRange.inertiaAt M g) D :=
    fun _ ht => size_from_lengths M (h _ ht)
  refine ⟨rfl,he,?_,fun _ hd => Signal.same_outcome H K hd he⟩
  intro t ht
  exact Signal.same_contacts H.flight K.flight ⟨ht,ht⟩
    (eventually_of_mem (H.flight.isOpen.mem_nhds ht) fun _ hu => he hu)

end ThreeBody.Space.Sides
