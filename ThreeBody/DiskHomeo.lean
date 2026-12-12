module

public import ThreeBody.PolarDisk

/-! # A homeomorphism of the closed disk taking radial segments to first-alignment arcs -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {Q : ℕ → Path E} {T t s : ℝ} {e u : E} {τ r : ℕ → ℝ}

variable {f g : ℝ → DiskPoint}

lemma History.radius (H : History E f) (hs : s ∈ unit) : radius2 (f s) ≤ 1/4 := by
  rcases hs.1.eq_or_lt with a|a
  · subst s; rw [H.start.1]; norm_num [radius2,pole]
  rcases hs.2.eq_or_lt with b|b
  · subst s; exact H.start.2.le
  exact (H.open_point ⟨a,b⟩).1.le

lemma History.nonzero (H : History E f) (hs : s ∈ Ioc (0:ℝ) 1) : f s ≠ pole := by
  rcases hs.2.eq_or_lt with he|he
  · subst s
    intro hi
    have h := H.start.2
    rw [hi] at h
    norm_num [Equator,pole,radius2] at h
  exact (H.open_point ⟨hs.1,he⟩).2

lemma History.identify (H : History E f) (G : History E g) (hs : s ∈ unit) (ht : t ∈ unit)
    (he : f s = g t) : s = t ∧ (s = 0 ∨ f 1 = g 1) := by
  rcases hs.1.eq_or_lt with e|e
  · subst s
    rcases ht.1.eq_or_lt with h|h
    · exact ⟨h,Or.inl rfl⟩
    exact False.elim (G.nonzero ⟨h,ht.2⟩ (he.symm.trans H.start.1))
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact False.elim (H.nonzero ⟨e,hs.2⟩ (he.trans G.start.1))
  obtain ⟨a,b⟩ := H.no_crossing G ⟨e,hs.2⟩ ⟨h,ht.2⟩ he
  exact ⟨b,Or.inr (congrFun a 1)⟩

/-- The compact parameter space has redundant representatives. The two maps
identify exactly the same representatives, so each factors through the other. -/
lemma match_disks (A : Cylinder → ClosedDisk) (ha : Continuous A)
    (hs : Function.Surjective A)
    (hh : ∀ x y, radialMap x = radialMap y ↔ A x = A y) :
    ∃ Φ : ClosedDisk ≃ₜ ClosedDisk, ∀ w, Φ (radialMap w) = A w := by
  let _ := compact_cylinder
  let _ := compact_disk
  obtain ⟨r,hr⟩ := radial_surj.hasRightInverse
  let F := A ∘ r
  have he (x : Cylinder) : F (radialMap x) = A x :=
    (hh _ _).mp (hr _)
  have hi : Function.Injective F := by
    intro x y h
    exact (hr x).symm.trans (((hh (r x) (r y)).mpr h).trans (hr y))
  have hu : Function.Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨radialMap x,(he x).trans hx⟩
  have hq := radial_cont.isClosedMap.isQuotientMap radial_cont radial_surj
  have hc : Continuous F := hq.continuous_iff.mpr ((funext he : F ∘ radialMap = A).symm ▸ ha)
  let R := Equiv.ofBijective F ⟨hi,hu⟩
  have hc' : Continuous R := hc
  exact ⟨hc'.homeoOfEquivCompactToT2,he⟩

/-- Straight radii are indexed by their boundary points. Their parameter is the
fraction of physical time, so this statement does not presume an initial longitude. -/
def Straightens (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : ClosedDisk ≃ₜ ClosedDisk) :=
  ∀ f, History E f → ∀ t ∈ unit, ∀ z : ClosedDisk, z.val = straightTo (f 1) t → (Φ z).val = f t

theorem disk_homeomorphism [ProperSpace E] (B : BasisPair e u) :
    ∃ Φ : ClosedDisk ≃ₜ ClosedDisk, Straightens E Φ := by
  obtain ⟨F,hc,hh⟩ := continuous_family B
  have h (j : Directions) := (hh j).1
  have he (j : Directions) := (hh j).2
  let A (w : Cylinder) : ClosedDisk := ⟨F w.1 w.2.val,(h w.1).radius w.2.property⟩
  have ha : Continuous A := hc.subtype_mk _
  have hs : Function.Surjective A := by
    intro z
    rcases z.property.eq_or_lt with hz|hz
    · obtain ⟨j,hj⟩ := contact_surjective (z := z.val) hz
      exact ⟨(j,⟨1,right⟩),Subtype.ext ((he j).trans hj)⟩
    by_cases hp : z.val = pole
    · obtain ⟨j,_⟩ := contact_surjective (z := (1,0)) (by norm_num [Equator,radius2])
      exact ⟨(j,⟨0,left⟩),Subtype.ext ((h j).start.1.trans hp.symm)⟩
    obtain ⟨⟨f,t⟩,⟨hf,ht,hft⟩,_⟩ := unique_interior B (z := z.val) hz hp
    obtain ⟨j,hj⟩ := contact_surjective hf.start.2
    have hf' := (h j).same_end hf ((he j).trans hj)
    exact ⟨(j,⟨t,Ioo_subset_Icc_self ht⟩),Subtype.ext ((congrFun hf' t).trans hft)⟩
  have eq (a b : Cylinder) : radialMap a = radialMap b ↔ A a = A b := by
    constructor
    · intro hr
      obtain ⟨ht,hj⟩ := radial_eq hr
      apply Subtype.ext
      change F a.1 a.2.val = F b.1 b.2.val
      rw [← ht]
      rcases hj with ho|ho
      · rw [ho,(h a.1).start.1,(h b.1).start.1]
      rw [(h a.1).same_end (h b.1) ((he a.1).trans (ho.trans (he b.1).symm))]
    intro hr
    obtain ⟨ht,hj⟩ := (h a.1).identify (h b.1) a.2.property b.2.property
      (congrArg Subtype.val hr)
    apply Subtype.ext
    change straightTo (contact a.1) a.2.val = straightTo (contact b.1) b.2.val
    rw [← ht]
    rcases hj with ho|ho
    · rw [ho,straight_zero,straight_zero]
    rw [← he,← he,ho]
  obtain ⟨Φ,hΦ⟩ := match_disks A ha hs eq
  refine ⟨Φ,?_⟩
  intro f hf t ht z hz
  obtain ⟨j,hj⟩ := contact_surjective hf.start.2
  have hf' := (h j).same_end hf ((he j).trans hj)
  have heq : z = radialMap (j,⟨t,ht⟩) :=
    Subtype.ext (hz.trans (congrArg (fun b => straightTo b t) hj.symm))
  rw [heq,hΦ]
  exact congrFun hf' t

theorem planar_disk :
    ∃ Φ : ClosedDisk ≃ₜ ClosedDisk, Straightens (EuclideanSpace ℝ (Fin 2)) Φ :=
  disk_homeomorphism plane_pair


/-- One map of the entire closed disk, including the limiting equilateral pole,
the three binary points and the three other Euler directions. -/
structure Foliation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : ClosedDisk ≃ₜ ClosedDisk) : Prop where
  arcs : Conjecture50 E
  paths : Straightens E Φ
  rim_fixed : ∀ z : ClosedDisk, Equator z.val → Φ z = z
  center_fixed : ∀ z : ClosedDisk, z.val = pole → Φ z = z

theorem foliation [ProperSpace E] (B : BasisPair e u) :
    ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, Foliation E Φ := by
  obtain ⟨Φ,hΦ⟩ := disk_homeomorphism B
  have H := conjecture50 B
  refine ⟨Φ,⟨H,hΦ,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨f,⟨hf,he⟩,_⟩ := H.boundary z.val hz
    exact Subtype.ext ((hΦ f hf 1 right z (by rw [straight_one,he])).trans he)
  · intro z hz
    obtain ⟨f,⟨hf,_⟩,_⟩ := H.boundary (1,0) (by norm_num [Equator,radius2])
    exact Subtype.ext ((hΦ f hf 0 left z (by rw [straight_zero,hz])).trans
      (hf.start.1.trans hz.symm))
  intro Ψ hΨ
  apply Homeomorph.ext
  intro z
  obtain ⟨j,t,ht,he⟩ := disk_as_radius z
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := H.boundary (contact j) (contact_equator j)
  have hh : z.val = straightTo (f 1) t := by rw [hf',he]
  have heq : Ψ z = Φ z := Subtype.ext
    ((hΨ.paths f hf t ht z hh).trans (hΦ f hf t ht z hh).symm)
  exact heq

theorem planar_foliation :
    ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, Foliation (EuclideanSpace ℝ (Fin 2)) Φ :=
  foliation plane_pair

theorem spatial_foliation :
    ∃! Φ : ClosedDisk ≃ₜ ClosedDisk, Foliation (EuclideanSpace ℝ (Fin 3)) Φ := by
  have h : Orthonormal ℝ (fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)) :=
    EuclideanSpace.orthonormal_single
  exact foliation (e := EuclideanSpace.single (0 : Fin 3) (1:ℝ))
    (u := EuclideanSpace.single (1 : Fin 3) (1:ℝ))
    ⟨h.1 0,h.1 1,h.2 (by decide : (0 : Fin 3) ≠ 1)⟩

end Shapes

end ThreeBody
