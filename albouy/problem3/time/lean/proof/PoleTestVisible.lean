import PoleTestRoom
import PoleTestPhase

/-! The chart contains an open observation patch at arbitrarily small positive inverse distance. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse


variable {p : Site} {d : ℕ} {g : RealPhase.Phase} {G : Space → ℝ}

/-- Any nonzero denominator modulo the whole real joint level is visible
at the boundary, even if it vanishes there after clearing powers. -/
theorem visible (a : Ready p.O G)
    (e : ∀ w, p.Legal w → G w = w.1^d * RealPhase.observe (p.phase w) g)
    (b : g ∉ RealPhase.equationsOf (p.m.shell p.h p.L)) : Visible p.O G := by
  obtain ⟨z,k,h,j⟩ := p.access
  apply a.visible p.isOpen k
  intro t
  let S := {r ∈ p.m.shell p.h p.L | RealPhase.observe (RealPhase.relative r) g = 0}
  have i : S ⊆ p.m.shell p.h p.L := fun _ c => c.1
  have y : ∀ᶠ w in 𝓝 ((0:ℝ),z), 0 < w.1 → p.Legal w ∧ p.hit w ∈ S := by
    filter_upwards [t,near k] with w u m l
    have f := m l
    refine ⟨f,f.enter,?_⟩
    rw [relative]
    exact (mul_eq_zero.mp ((e w f).symm.trans (not_ne_iff.mp u))).resolve_left
      (pow_ne_zero _ l.ne')
  obtain ⟨U,r,V,c,hv⟩ := mem_nhds_prod_iff.mp y
  obtain ⟨s,m,n⟩ := (show ∃ s ∈ U, (0:ℝ) < s from by
    obtain ⟨s,g⟩ := (Filter.Eventually.and
      (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ U from mem_nhdsWithin_of_mem_nhds r)
      self_mem_nhdsWithin).exists
    exact ⟨s,g⟩)
  have sur := room (s:=s) (S:=S) h j
    (Filter.mem_of_superset c (fun u h' => hv (a:=(s,u)) ⟨m,h'⟩ n))
  apply b
  rw [←(Patch.dense i sur).2]
  rintro _ ⟨u,l,rfl⟩
  exact l.2

end
end Three.PoleChart.Site
