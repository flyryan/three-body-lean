import PhaseHeightsFinal

/-! A single cross product chooses which axis carries the angular momentum. -/
namespace Three.PhaseSector
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool}


open scoped Classical

def chosen (t : Edge) (r : Snapshot) : Bool :=
  if SpinAxis.Fixed t false r then false else true

theorem both (s : r∈m.shell h ℓ) (a : twin m t=Jacobi.opposite m (Axial.right t))
    (u : SpinAxis.Fixed t false r) (v : SpinAxis.Fixed t true r) : ℓ=0 := by
  have g:=SpinAxis.angular s a
  change B t r.1.pair ×₃ B t r.2.pair=0 at u
  change Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0 at v
  rw [u,v,smul_zero,smul_zero,zero_add] at g
  exact (smul_eq_zero.mp g).resolve_left (mul_ne_zero two_ne_zero m.mass_pos.ne')

theorem index (s : r∈m.shell h ℓ) (l : ℓ≠0)
    (a : twin m t=Jacobi.opposite m (Axial.right t)) (k : SpinAxis.Fixed t j r) :
    chosen t r=j := by
  unfold chosen
  cases j
  · exact ite_eq_left k
  exact ite_eq_right (fun f=>l (both s a f k))

theorem single (u : m.Valid r) (n : ¬IsoEqual.test r) {d : Edge}
    (a : twin m t=Jacobi.opposite m (Axial.right t)) (b : IsoJets.orthogonal t r)
    (c : twin m d=Jacobi.opposite m (Axial.right d)) (e : IsoJets.orthogonal d r) :
    t=d :=
  Classical.byContradiction fun k=>n (IsoCartesian.unambiguous u k (.inr ⟨a,b⟩) (.inr ⟨c,e⟩))

end
end Three.PhaseSector
