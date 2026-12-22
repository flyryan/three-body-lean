module

public import SideLaw.Tangent
public import SideLaw.Edges

/-! # Propagation on the common time interval -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Sides.Direct
open ThreeBody.Release
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ}

def field (M : Masses) (z : Pair × Pair) : Pair × Pair :=
  (z.2,M.accel z.1.1,M.accel z.1.2)

def path (f g : ℝ → Triple3) (s : ℝ) : Pair × Pair :=
  ((f s,g s),deriv f s,deriv g s)

/-- While both motions exist, membership is locally constant. At a possible
boundary point only the positions are known to be continuous. Membership of
the positions excludes a binary and restores continuity of the velocities. -/
lemma locally (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hu : Uniform P V) (he : rows P V = rows Q W) (ht : t ∈ D ∩ F) :
    let L := space P V Q W
    ∀ᶠ s in 𝓝 t, path f g t ∈ L.prod L ↔ path f g s ∈ L.prod L := by
  let L := space P V Q W
  have A := H.flight.laws _ ht.1
  have B := K.flight.laws _ ht.2
  by_cases hp : (f t,g t) ∈ L
  · obtain ⟨r,ha,hb⟩ := common hu he hp
    have oa := ordinary A.apart ha
    have ob := ordinary B.apart hb
    have sol : ∀ᶠ s in 𝓝 t, HasDerivAt (path f g) (field M (path f g s)) s := by
      filter_upwards [H.flight.isOpen.mem_nhds ht.1,K.flight.isOpen.mem_nhds ht.2,
        Sundman.ordinary_near A.cont oa,Sundman.ordinary_near B.cont ob] with s hs ht oa' ob'
      obtain ⟨_,df,ddf⟩ := (H.flight.laws _ hs).regular oa'
      obtain ⟨_,dg,ddg⟩ := (K.flight.laws _ ht).regular ob'
      exact (df.hasDerivAt.prodMk dg.hasDerivAt).prodMk (ddf.prodMk ddg)
    by_cases hv : path f g t ∈ L.prod L
    · have sm : ContDiffAt ℝ 1 (field M) (path f g t) :=
        contDiffAt_snd.prodMk (((accel_regular M oa).comp (f := fun z : Pair × Pair => z.1.1) (path f g t) contDiffAt_fst.fst).prodMk
          ((accel_regular M ob).comp (f := fun z : Pair × Pair => z.1.2) (path f g t) contDiffAt_fst.snd))
      have h := tangent (S := L.prod L) (fun z hz => ⟨hz.2,stable M hu he hz.1⟩) sm sol hv
      exact h.mono fun _ hs => iff_of_true hv hs
    · have h := sol.self_of_nhds.continuousAt.preimage_mem_nhds
        ((L.prod L).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hv)
      exact Filter.eventually_of_mem h fun _ hs => iff_of_false hv hs
  · have h : ∀ᶠ s in 𝓝 t, (f s,g s) ∉ L := A.cont.prodMk_nhds B.cont
      (L.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hp)
    exact h.mono fun _ hs =>
      iff_of_false (fun h' => hp h'.1) (fun h' => hs h'.1)

lemma initial (P V Q W : Triple3) :
    (P,Q) ∈ space P V Q W ∧ (V,W) ∈ space P V Q W := by
  unfold space
  rw [Submodule.mem_comap,Submodule.mem_comap]
  exact ⟨Submodule.subset_span (by left; rfl),Submodule.subset_span (by right; rfl)⟩

lemma equilateral (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hu : Uniform P V) (he : rows P V = rows Q W) (ht : t ∈ D ∩ F) :
    ∃ r, distances (f t) = (r,r,r) ∧ distances (g t) = (r,r,r) := by
  let L := space P V Q W
  have h0 : path f g 0 ∈ L.prod L := by
    change (f 0,g 0) ∈ L ∧ (deriv f 0,deriv g 0) ∈ L
    rw [H.position,K.position,H.velocity.deriv,K.velocity.deriv]
    exact initial P V Q W
  have hc := (H.flight.interval.ordConnected.inter K.flight.interval.ordConnected).isPreconnected
  let inL (u : ℝ) := path f g u ∈ L.prod L
  have hh := hc.induction₂ (fun s u => inL s ↔ inL u)
    (fun _ hs => (locally H K hu he hs).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show 0 ∈ D ∩ F from ⟨H.flight.origin,K.flight.origin⟩) ht
  exact common (z := (f t,g t)) hu he (hh.mp h0).1

end ThreeBody.Space.Sides.Direct
