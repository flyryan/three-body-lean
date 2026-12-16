module

public import ThreeBody.SpatialSampleWorst

/-! # Two first collisions indistinguishable by a less precise measurement -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Many (empty Realizes)
variable {j : Data}

theorem Conflict.failure (h : Conflict M t m) (ha : α<((m+1:ℕ):ℝ)/3) :
    ∃ X Y : Trial t, X.mass=M ∧ Y.mass=M ∧ Dates.First X ∧ Dates.First Y ∧
      empty.reads (Parameters.signal X) (Parameters.signal Y) ∧ ¬same M X Y ∧
      ∀ c : ℝ, 0<c → ∀ᶠ s in 𝓝[≠] t, s∈X.life ∧ s∈Y.life ∧
        |X.size s-Y.size s| ≤ c*|s-t|^α := by
  obtain ⟨X,Y,hx,hy,hu,hv,hr,hj,hk⟩ := h
  refine ⟨X,Y,hx,hy,hu,hv,hr,fun hh => hk ((weaker hx hy hh).all_orders _),?_⟩
  intro c hc
  filter_upwards [(disappear hj ha).eventually (gt_mem_nhds hc),
    mem_nhdsWithin_of_mem_nhds (X.valid.flight.isOpen.mem_nhds X.inside),
    mem_nhdsWithin_of_mem_nhds (Y.valid.flight.isOpen.mem_nhds Y.inside),
    self_mem_nhdsWithin] with s hs ha hb ht
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from ht))
  exact ⟨ha,hb,((div_lt_iff₀ (Real.rpow_pos_of_pos hp _)).mp hs).le⟩

theorem Conflict.adjust (h : Conflict M t m) (hs : 0<s) : Conflict M s m := by
  obtain ⟨x,y,m,m',hx,hy,hr,hj,hk⟩ := h
  obtain ⟨_,hl,ht⟩ := Similarity.scale_exists hs hx.1
  obtain ⟨x',a,b,_,_,c'⟩ := Dates.longer hl hs ht hx
  obtain ⟨y',a',b',_,_,d'⟩ := Dates.longer hl hs ht hy
  refine ⟨x',y',a.trans m,a'.trans m',b,b',?_,(Dates.equivalent hl c' d').mpr hj,
    mt (Dates.equivalent hl c' d').mp hk⟩
  intro n hn
  rw [c',d',Similarity.change,Similarity.change,hr n hn]

theorem Conflict.rotate (h : Conflict M t m) : Conflict (masses M) t m := by
  obtain ⟨x,y,m,m',hx,hy,hr,hj,hk⟩ := h
  have eq (X : Trial t) : Parameters.signal (Dates.rotate X)=Parameters.signal X := by
    unfold Parameters.signal
    rw [Dates.same]
  refine ⟨Dates.rotate x,Dates.rotate y,congrArg masses m,congrArg masses m',
    hx.rotate',hy.rotate',?_,?_,?_⟩
  · rwa [eq,eq]
  · unfold Double.Trial.agrees
    rwa [Dates.same,Dates.same]
  unfold Double.Trial.agrees
  rwa [Dates.same,Dates.same]

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
