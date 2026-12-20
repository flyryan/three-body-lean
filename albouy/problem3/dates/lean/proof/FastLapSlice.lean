import FastLapRoom

/-! The analogous detection on any prescribed compatible plane. -/
namespace Three.FastLap
noncomputable section
open Filter Topology Set PoleClock PoleEllipse PoleChart FastTurn

open PoleFlat
variable {p : Site} {l : V ℝ} {c ε : ℝ}

open RealPhase in
theorem slice (q : PlaneGap.compatible l p.L)
    {d : ℕ} {g : Phase} {G : Space → ℝ}
    (a : Ready ((shift l) ⁻¹' p.O) G)
    (e : ∀ w, p.Legal (pass (shift l) w) →
       G w = w.1^d * observe (p.phase (pass (shift l) w)) g)
    (b : g ∉ equationsOf (PlaneGap.slice p.m p.h p.L l)) :
    Visible ((shift l) ⁻¹' (tight p c ε).O) G := by
  obtain ⟨A⟩ := exists_pair l
  obtain ⟨u,k,dspin⟩ := A.start (tight p c ε) q
  change A.decode p u ∈ (tight p c ε).O at k
  have c₀ : A.spin p u ≠ 0 := dspin
  have r : A.decode p u ∈ (shift l) ⁻¹' (tight p c ε).O := by
    simpa only [Set.mem_preimage,fixed (A.plane p u)] using k
  apply (weaken a (preimage_mono (f:=shift l) shrink)).visible
    ((tight p c ε).isOpen.preimage (shift l).continuous) r
  intro t
  let S := {r ∈ PlaneGap.slice p.m p.h p.L l | observe (relative r) g = 0}
  have i : S ⊆ PlaneGap.slice p.m p.h p.L l := fun _ j => j.1
  obtain ⟨U,m,V,n,both⟩ := mem_nhds_prod_iff.mp (t.and (Site.near (p:=p) (z:=A.decode p u) (shrink k)))
  obtain ⟨s,h,j⟩ := (show ∃ s ∈ U, (0:ℝ) < s from by
    obtain ⟨s,v⟩ := (Filter.Eventually.and
      (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ U from mem_nhdsWithin_of_mem_nhds m)
      self_mem_nhdsWithin).exists
    exact ⟨s,v⟩)
  have open_image : Patch.room S (A.rows p s) := by
    refine ⟨u,?_⟩
    filter_upwards [(A.decodeA p c₀).continuousAt.eventually n,
      (A.spinA p u).continuousAt.eventually_ne c₀] with y z w
    obtain ⟨hG,hL⟩ := both (a:=(s,A.decode p y)) ⟨h,z⟩
    have l' : p.Legal (s,A.decode p y) := hL j
    have h0 : G (s,A.decode p y) = 0 := by
      exact not_ne_iff.mp hG
    refine ⟨_,⟨(A.plane p y).inside q.2 l',?_⟩,(A.render l').trans (A.reads p q w)⟩
    rw [Site.relative]
    have hv : pass (shift l) (s,A.decode p y) = (s,A.decode p y) := by
      rw [forwarded,fixed (A.plane p y)]
    have eg := e (s,A.decode p y) (by rw [hv]; exact l')
    rw [hv] at eg
    exact (mul_eq_zero.mp (eg.symm.trans h0)).resolve_left (pow_ne_zero _ j.ne')
  apply b
  rw [←dense q i open_image]
  rintro _ ⟨_,u,rfl⟩
  exact u.2

end
end Three.FastLap
