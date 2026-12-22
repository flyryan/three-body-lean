import ScaleFamilyLevel

/-! Lift the one-clock extension to ordinary arcs, with the observed energy and angular momentum levels. -/
namespace Three.ScaleFamily
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFinish Filter Topology
variable {m : Data} {q v : Point} {p : State} {r : Snapshot} {S : Set Snapshot}


theorem as_single (R : ScaleRay.Path) (x : ℝ) (s : Snapshot)
    (a : m.Valid (R.launch s x))
    (h : ∀ f : Sampled.Poly 1, R.Observes m s once x f) :
    Single m (R.launch s x).1.pair (R.launch s x).2.pair := by
  apply ScaleFinish.single
  intro f I Q V b t g j e d y u
  have z : (Q b,V b)=R.launch s x := by
    apply Prod.ext
    · rw [←m.centered_body (g.center b j),e,m.centered_body a.2.1]
    · rw [←m.centered_body (g.velocity b j),d,m.centered_body a.2.2]
  rw [shellAt,m.centered_body a.2.1,m.centered_body a.2.2]
  exact h f g j z y u

theorem ray (R : ScaleRay.Path) (g : ImpulseBridge.Eligible m p) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ x : ℝ, 0 < x → x ∉ bad →
      let z := R.launch (m.restore p) x
      Single m z.1.pair z.2.pair ∧ Covers m z := by
  have e : StrictMono once := fun i j a => by omega
  obtain ⟨B,u,t⟩ := scales R g (fun _ => one_pos) e
  refine ⟨B,u,?_⟩
  intro x a d
  have k := R.valid (placement m (FreeRank.clear g)) a
  have j : Single m (R.launch (m.restore p) x).1.pair (R.launch (m.restore p) x).2.pair :=
    as_single R x _ k (t x a d)
  exact ⟨j,covers k j⟩

end
end Three.ScaleFamily
