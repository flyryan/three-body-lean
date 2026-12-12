module

public import ThreeBody.PhysicalFirst

/-! # First alignment for physical triples at any common mass and coupling -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

open Variational

/-- The positions and equations of three bodies appear in Eject. Each point
in a history is computed from just the three ordered side lengths. -/
structure Alignment (U : Units) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Prop where
  finite : ∀ {T : ℝ} {q v : ℝ → Bodies E}, Eject U.bodies T q v →
    ∀ t ∈ Ioo 0 T, ¬equilateral (q t) →
      ∃ S Q V, T ≤ S ∧ Eject U.bodies S Q V ∧ lineup (Q S) ∧
        EqOn Q q (Icc 0 T) ∧ EqOn V v (Ioo 0 T)
  geometry : ∀ f, Observed U E f → Continuous f ∧ f 0 = pole ∧ Equator (f 1) ∧
    ∀ t ∈ inside, Interior (f t) ∧ f t ≠ pole
  boundary : ∀ z, Equator z → ∃! f, Observed U E f ∧ f 1 = z
  disjoint : ∀ f g, Observed U E f → Observed U E g →
    ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, f s = g t → f = g ∧ s = t
  covering : ∀ z, Interior z → z ≠ pole →
    ∃! w : (ℝ → DiskPoint) × ℝ, Observed U E w.1 ∧ w.2 ∈ inside ∧ w.1 w.2 = z

theorem alignment (C : Conjecture50 E) (U : Units) : Alignment U E := by
  refine ⟨fun h _ ht hn => h.first C ht hn,?_,?_,?_,?_⟩
  · exact fun f h => C.geometry f h.history
  · simpa only [observed_iff] using C.boundary
  · exact fun f g h k => C.disjoint f g h.history k.history
  simpa only [observed_iff] using C.covering

theorem planar (U : Units) : Alignment U (EuclideanSpace ℝ (Fin 2)) :=
  alignment Shapes.planar U

theorem spatial (U : Units) : Alignment U (EuclideanSpace ℝ (Fin 3)) :=
  alignment Shapes.spatial U

/-- The map sends each straight radius to its observed shape history. -/
structure MapOfHistories (U : Units) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : ClosedDisk ≃ₜ ClosedDisk) : Prop where
  paths : ∀ f, Observed U E f → ∀ t ∈ unit, ∀ z : ClosedDisk,
    z.val = straightTo (f 1) t → (Φ z).val = f t
  rim_fixed : ∀ z : ClosedDisk, Equator z.val → Φ z = z
  center_fixed : ∀ z : ClosedDisk, z.val = pole → Φ z = z

theorem disk (U : Units) (C : ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, Foliation E Φ) :
    ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, MapOfHistories U E Φ := by
  obtain ⟨Φ,hΦ,H⟩ := C
  refine ⟨Φ,⟨fun f hf => hΦ.paths f hf.history,hΦ.rim_fixed,hΦ.center_fixed⟩,?_⟩
  intro Ψ hΨ
  exact H Ψ ⟨hΦ.arcs,fun f hf => hΨ.paths f ((observed_iff U E f).mpr hf),
    hΨ.rim_fixed,hΨ.center_fixed⟩

theorem planar_disk (U : Units) :
    ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, MapOfHistories U (EuclideanSpace ℝ (Fin 2)) Φ :=
  disk U Shapes.planar_foliation

theorem spatial_disk (U : Units) :
    ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, MapOfHistories U (EuclideanSpace ℝ (Fin 3)) Φ :=
  disk U Shapes.spatial_foliation

end Uniform

end ThreeBody
