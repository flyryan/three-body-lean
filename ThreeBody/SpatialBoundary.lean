module

public import ThreeBody.SpatialBinary

/-! # Existence and uniqueness from physical data at a binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {x y : E} {X : Bodies E}

def Contact₁ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E) (z : ℝ → Phase) : Prop :=
  Run M e z ∧ orbit M e z 0 = centered M X ∧
  HasDerivAt (fun t => (orbit M e z t).2.2) v 0 ∧
  Tendsto (fun t => unitEdge ((orbit M e z t).2.1 - (orbit M e z t).1)) (𝓝[≠] 0) (𝓝 d)

lemma Run.match₁ (H : Run M e z) (I : Run M e w) (hz : r₁ (z 0) = 0)
    (hx : orbit M e z 0 = orbit M e w 0)
    (hv : HasDerivAt (fun u => (orbit M e w u).2.2) (vel M (z 0)).2.2 0)
    (hr : Tendsto (fun u => unitEdge ((orbit M e w u).2.1 - (orbit M e w u).1))
      (𝓝[≠] 0) (𝓝 (ray (z 0).2.1))) : Match M e z w := by
  rw [H.starts.1,I.starts.1] at hx
  have hw := (((H.valid 0).same_radii (I.valid 0) hx).1).symm.trans hz
  have hh := (I.spectator₁ hw).1
  have h := I.direction₁ hw
  rw [clock_zero] at hh h
  exact H.related I ((H.valid 0).contact₁_turns (I.valid 0) (H.full 0).1 hz hx
    (hv.unique hh) (tendsto_nhds_unique hr h))

theorem contact₁ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.1 = X.2.1) (hy : X.2.1 ≠ X.2.2) (hd : ‖d‖ = 1) :
    ∃ z, Contact₁ M e X v d z ∧ ∀ w, Contact₁ M e X v d w → Match M e z w := by
  obtain ⟨p,hp,hR,hr,hX,hv,hg⟩ := lift_contact₁ M e X v d hx hy hd
  obtain ⟨z,⟨hz,H⟩,_⟩ := unique_run hR hp
  subst p
  have hh := (H.spectator₁ hr).1
  have h := H.direction₁ hr
  rw [clock_zero,hv] at hh
  rw [clock_zero,hg] at h
  have hs := H.starts.1.trans hX
  refine ⟨z,⟨H,hs,hh,h⟩,?_⟩
  rintro w ⟨I,hq,hs',hm⟩
  apply H.match₁ I hr (hs.trans hq.symm)
  · rwa [hv]
  rwa [hg]

def Contact₂ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E) (z : ℝ → Phase) : Prop :=
  Run M e z ∧ orbit M e z 0 = centered M X ∧
  HasDerivAt (fun t => (orbit M e z t).1) v 0 ∧
  Tendsto (fun t => unitEdge ((orbit M e z t).2.2 - (orbit M e z t).2.1)) (𝓝[≠] 0) (𝓝 d)

lemma Run.match₂ (H : Run M e z) (I : Run M e w) (hz : r₂ (z 0) = 0)
    (hx : orbit M e z 0 = orbit M e w 0)
    (hv : HasDerivAt (fun u => (orbit M e w u).1) (vel M (z 0)).1 0)
    (hr : Tendsto (fun u => unitEdge ((orbit M e w u).2.2 - (orbit M e w u).2.1))
      (𝓝[≠] 0) (𝓝 (ray (z 0).2.2.1))) : Match M e z w := by
  rw [H.starts.1,I.starts.1] at hx
  have hw := (((H.valid 0).same_radii (I.valid 0) hx).2.1).symm.trans hz
  have hh := (I.spectator₂ hw).1
  have h := I.direction₂ hw
  rw [clock_zero] at hh h
  exact H.related I ((H.valid 0).contact₂_turns (I.valid 0) (H.full 0).1 hz hx
    (hv.unique hh) (tendsto_nhds_unique hr h))

theorem contact₂ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.2.1 = X.2.2) (hy : X.2.2 ≠ X.1) (hd : ‖d‖ = 1) :
    ∃ z, Contact₂ M e X v d z ∧ ∀ w, Contact₂ M e X v d w → Match M e z w := by
  obtain ⟨p,hp,hR,hr,hX,hv,hg⟩ := lift_contact₂ M e X v d hx hy hd
  obtain ⟨z,⟨hz,H⟩,_⟩ := unique_run hR hp
  subst p
  have hh := (H.spectator₂ hr).1
  have h := H.direction₂ hr
  rw [clock_zero,hv] at hh
  rw [clock_zero,hg] at h
  have hs := H.starts.1.trans hX
  refine ⟨z,⟨H,hs,hh,h⟩,?_⟩
  rintro w ⟨I,hq,hs',hm⟩
  apply H.match₂ I hr (hs.trans hq.symm)
  · rwa [hv]
  rwa [hg]

def Contact₃ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E) (z : ℝ → Phase) : Prop :=
  Run M e z ∧ orbit M e z 0 = centered M X ∧
  HasDerivAt (fun t => (orbit M e z t).2.1) v 0 ∧
  Tendsto (fun t => unitEdge ((orbit M e z t).1 - (orbit M e z t).2.2)) (𝓝[≠] 0) (𝓝 d)

lemma Run.match₃ (H : Run M e z) (I : Run M e w) (hz : r₃ (z 0) = 0)
    (hx : orbit M e z 0 = orbit M e w 0)
    (hv : HasDerivAt (fun u => (orbit M e w u).2.1) (vel M (z 0)).2.1 0)
    (hr : Tendsto (fun u => unitEdge ((orbit M e w u).1 - (orbit M e w u).2.2))
      (𝓝[≠] 0) (𝓝 (ray (z 0).2.2.2))) : Match M e z w := by
  rw [H.starts.1,I.starts.1] at hx
  have hw := (((H.valid 0).same_radii (I.valid 0) hx).2.2).symm.trans hz
  have hh := (I.spectator₃ hw).1
  have h := I.direction₃ hw
  rw [clock_zero] at hh h
  exact H.related I ((H.valid 0).contact₃_turns (I.valid 0) (H.full 0).1 hz hx
    (hv.unique hh) (tendsto_nhds_unique hr h))

theorem contact₃ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.2.2 = X.1) (hy : X.1 ≠ X.2.1) (hd : ‖d‖ = 1) :
    ∃ z, Contact₃ M e X v d z ∧ ∀ w, Contact₃ M e X v d w → Match M e z w := by
  obtain ⟨p,hp,hR,hr,hX,hv,hg⟩ := lift_contact₃ M e X v d hx hy hd
  obtain ⟨z,⟨hz,H⟩,_⟩ := unique_run hR hp
  subst p
  have hh := (H.spectator₃ hr).1
  have h := H.direction₃ hr
  rw [clock_zero,hv] at hh
  rw [clock_zero,hg] at h
  have hs := H.starts.1.trans hX
  refine ⟨z,⟨H,hs,hh,h⟩,?_⟩
  rintro w ⟨I,hq,hs',hm⟩
  apply H.match₃ I hr (hs.trans hq.symm)
  · rwa [hv]
  rwa [hg]

end ThreeBody.Space
