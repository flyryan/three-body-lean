import PoleFlatRows
import PoleFlatContinuous
import PoleFlatAccess
import PoleFlatPhysical

/-! A denominator nonzero on the prescribed planar slice is detected on the restricted chart. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart

variable {p : Site} {z : State} {w : Space} {l x : V ℝ}


open RealPhase in
theorem visible (q : PlaneGap.compatible l p.L)
    {d : ℕ} {g : Phase} {G : Space → ℝ}
    (a : Ready p.O G)
    (e : ∀ w, p.Legal w → G w = w.1^d * observe (p.phase w) g)
    (b : g ∉ equationsOf (PlaneGap.slice p.m p.h p.L l)) :
    Visible ((shift l) ⁻¹' p.O) (G ∘ pass (shift l)) := by
  obtain ⟨A⟩ := exists_pair l
  obtain ⟨u,k,c⟩ := A.start p q
  have r : A.decode p u ∈ (shift l) ⁻¹' p.O := by
    simpa only [Set.mem_preimage,fixed (A.plane p u)] using k
  apply (reflect _ a).visible (p.isOpen.preimage (shift l).continuous) r
  intro t
  let S := {r ∈ PlaneGap.slice p.m p.h p.L l | observe (relative r) g = 0}
  have i : S ⊆ PlaneGap.slice p.m p.h p.L l := fun _ j => j.1
  obtain ⟨U,m,V,n,both⟩ := mem_nhds_prod_iff.mp (t.and (Site.near k))
  obtain ⟨s,h,j⟩ := (show ∃ s ∈ U, (0:ℝ) < s from by
    obtain ⟨s,v⟩ := (Filter.Eventually.and
      (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ U from mem_nhdsWithin_of_mem_nhds m)
      self_mem_nhdsWithin).exists
    exact ⟨s,v⟩)
  have open_image : Patch.room S (A.rows p s) := by
    refine ⟨u,?_⟩
    filter_upwards [(A.decodeA p c).continuousAt.eventually n,
      (A.spinA p u).continuousAt.eventually_ne c] with y z w
    obtain ⟨hG,hL⟩ := both (a:=(s,A.decode p y)) ⟨h,z⟩
    have l' : p.Legal (s,A.decode p y) := hL j
    have h0 : G (s,A.decode p y) = 0 := by
      simpa only [Function.comp_apply,forwarded,fixed (A.plane p y), not_ne_iff] using hG
    refine ⟨_,⟨(A.plane p y).inside q.2 l',?_⟩,(A.render l').trans (A.reads p q w)⟩
    rw [Site.relative]
    exact (mul_eq_zero.mp ((e _ l').symm.trans h0)).resolve_left (pow_ne_zero _ j.ne')
  apply b
  rw [←dense q i open_image]
  rintro _ ⟨_,u,rfl⟩
  exact u.2

end
end Three.PoleFlat
