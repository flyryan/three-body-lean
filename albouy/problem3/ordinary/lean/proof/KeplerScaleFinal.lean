import KeplerScaleTransfer

/-! All time-dependent polynomial identities on a full arc are invariant under positive Kepler similarity. -/
namespace Three.KeplerScale
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField Sampled Filter Topology
variable {m : Data} {I : Set ℝ} {Q V : ℝ → Triple} {a b s t : ℝ} {r z : Snapshot} {n : ℕ} {c : Fin n → ℝ}


def Law (m : Data) (r : Snapshot) (c : Fin n → ℝ) :=
  ∀ ⦃I Q V⦄, m.CartesianMotion I Q V → ∀ ⦃s t⦄, s∈I → (Q s,V s)=r → t∈times I s c →
    ∀ P : Sampled.Poly n, (∀ᶠ u in 𝓝 t, watch Q V s c u P=0) →
      Clocks.allValues (WeakRank.level m r) P

theorem transfer (k : 0<a) (g : Law m r c) : Law m (change a r) c := by
  intro I Q V d s t h e j P u
  have i : clock a s ∈ timesAt a I := by
    change a^3 * clock a s ∈ I
    rwa [clock_cancel k]
  exact product k (g (motion k d) i (start k e) (dates k j) _ (germ k d j u))

theorem similarity (k : 0<a) : Law m (change a r) c ↔ Law m r c := by
  refine ⟨fun h => ?_,transfer k⟩
  have w := undo (inv_pos.mpr k) r
  rw [inv_inv] at w
  rw [←w]
  exact transfer (inv_pos.mpr k) h

theorem single (d : m.Valid r) (h : Law m r ScaleFinish.once) :
    ScaleFinish.Single m r.1.pair r.2.pair := by
  apply ScaleFinish.single
  intro f I Q V s t g j e l y u
  have z : (Q s,V s)=r := by
    apply Prod.ext
    · rw [←m.centered_body (g.center s j),e,m.centered_body d.2.1]
    · rw [←m.centered_body (g.velocity s j),l,m.centered_body d.2.2]
  rw [shellAt,m.centered_body d.2.1,m.centered_body d.2.2]
  exact h g j z y f u

theorem rule (R : ScaleRay.Path) {x : ℝ} {p : Snapshot}
    (h : ∀ f : Sampled.Poly n, R.Observes m p c x f) :
    Law m (R.launch p x) c :=
  fun _ _ _ z _ _ t e a f g => h f z t e a g

end
end Three.KeplerScale
