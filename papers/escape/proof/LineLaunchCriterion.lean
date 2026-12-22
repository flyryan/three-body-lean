import LineLaunchMotion

/-! The shape test uses only positions, velocities and the three masses. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


def test (m : Data) (r : Snapshot) : Prop :=
  let t := ratio r.1.pair
  y r.1.pair=t • x r.1.pair ∧ y r.2.pair=t • x r.2.pair ∧ central m t

theorem test_iff (v : m.Valid r) : test m r ↔ ∃ t, Alike m r t := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨_,a,b,same_force c a⟩
  rintro ⟨u,a⟩
  have f : ratio r.1.pair=u := by
    rw [ratio,a.pos,dot_mul,mul_div_cancel_right₀ _ (norm_positive (x_ne v)).ne']
  unfold test
  rw [f]
  exact ⟨a.pos,a.vel,a.central v⟩

theorem euler (v : m.Valid r) : test m r ↔ Euler m (hull m r) := by
  rw [test_iff v]
  constructor
  · rintro ⟨t,a⟩
    have c := a.central v
    refine ⟨t,c,?_⟩
    intro z j
    obtain ⟨J,q,w,i,d,e,k⟩ := m.local_existence j.1
    have g : (q 0,w 0) = z := Prod.ext d e
    have j' : (q 0,w 0)∈hull m r := by rw [g]; exact j
    have h := (fixed_iff (t:=t) k i).mp (fun _ l => on_hull v a (persistent m r k i l j'))
    rwa [g] at h
  rintro ⟨t,_,b⟩
  exact ⟨t,b r (seed v)⟩

theorem on_motion (c : m.CartesianMotion I p v) (j : s∈I) :
    test m (p s,v s) ↔ SingleShape (arc I p v) := by
  rw [test_iff (valid c _ (holds j)),arc_iff c j]

end
end Three.LineLaunch
