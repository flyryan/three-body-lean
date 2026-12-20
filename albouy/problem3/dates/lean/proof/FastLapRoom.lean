import FastLapCut

/-! A spatial polynomial surviving on the true energy level is seen even on a fast open patch. -/
namespace Three.FastLap
noncomputable section
open Filter Topology Set PoleClock PoleEllipse PoleChart FastTurn

open PoleChart.Site

lemma weaken {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O U : Set E} {f : ℝ × E → ℝ} (a : Ready O f) (h : U ⊆ O) : Ready U f := by
  induction a with
  | base a => exact .base (fun x k => a x (h k))
  | par => exact .par
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ n a => exact .inv a (fun x k => n _ (h k))
  | sqrt _ n a => exact .sqrt a (fun x k => n _ (h k))

variable {p : Site} {d : ℕ} {g : RealPhase.Phase} {G : Space → ℝ} {c ε : ℝ}

theorem space (a : Ready p.O G)
    (e : ∀ w, p.Legal w → G w = w.1^d * RealPhase.observe (p.phase w) g)
    (b : g ∉ RealPhase.equationsOf (p.m.shell p.h p.L)) : Visible (tight p c ε).O G := by
  obtain ⟨z,k,h,j⟩ := (tight p c ε).access
  apply (weaken a shrink).visible (tight p c ε).isOpen k
  intro t
  let S := {r ∈ p.m.shell p.h p.L | RealPhase.observe (RealPhase.relative r) g = 0}
  have i : S ⊆ p.m.shell p.h p.L := fun _ c => c.1
  have y : ∀ᶠ w in 𝓝 ((0:ℝ),z), 0 < w.1 → p.Legal w ∧ p.hit w ∈ S := by
    filter_upwards [t,Site.near (shrink k)] with w u m l
    have f := m l
    refine ⟨f,f.enter,?_⟩
    rw [Site.relative]
    exact (mul_eq_zero.mp ((e w f).symm.trans (not_ne_iff.mp u))).resolve_left
      (pow_ne_zero _ l.ne')
  obtain ⟨U,r,V,c,hv⟩ := mem_nhds_prod_iff.mp y
  obtain ⟨s,m,n⟩ := (show ∃ s ∈ U, (0:ℝ) < s from by
    obtain ⟨s,g⟩ := (Filter.Eventually.and
      (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ U from mem_nhdsWithin_of_mem_nhds r)
      self_mem_nhdsWithin).exists
    exact ⟨s,g⟩)
  have sur := Site.room (p:=p) (s:=s) (S:=S) h j
    (Filter.mem_of_superset c (fun u h' => hv (a:=(s,u)) ⟨m,h'⟩ n))
  apply b
  rw [←(Patch.dense i sur).2]
  rintro _ ⟨u,l,rfl⟩
  exact l.2

end
end Three.FastLap
