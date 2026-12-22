import TailPairUnits

/-! Actual physical trajectories give a valid edge of the all-degree reachability relation. -/
namespace Three.TailPair
noncomputable section
open RealPhase TailKernel TailChart TailFlight PathForce Filter Topology
variable {m : Data} {a b : Point} {k T s : ℝ} {H : Track}

variable {H' : Track} {σ d ν : ℝ}

def entry (m : Data) (k : ℝ) (a b : Point) (H : Track) (σ : ℝ) : State :=
  (pos m k a b H 0, σ • vel m k a H 0)

theorem initial (m : Data) (k : ℝ) (a b : Point) (H : Track) (σ d ν : ℝ) :
    run m k a b H σ d ν 0 = stretch d ν (entry m k a b H σ) := by
  simp only [run,stretch,entry,mul_zero,smul_smul,mul_comm ν σ]

theorem safe_ray (u : Sol m k a b H) (e : Scales m k d ν) (w : σ^2=1) :
    ∀ᶠ t in atTop, Apart (run m k a b H σ d ν (σ*t)).1 :=
  (eventually_ge_atTop (0:ℝ)).mono fun t i =>
    (ordinary u e w).ok _ (e.ray w t i)

theorem step (u : Sol m k a b H) (v : Sol m k a (alter m k a b s) H')
    (e : Scales m k d ν) (w : σ^2=1) :
    EndShift.move m (bodies m (stretch d ν (entry m k a b H σ)))
      (bodies m (stretch d ν (entry m k a (alter m k a b s) H' σ))) := by
  have nz : σ≠0 := fun z => by simp [z] at w
  obtain ⟨i,j⟩ := flight u e w
  obtain ⟨x,y⟩ := flight v e w
  refine ⟨σ,s,_,_,_,_,_,_,nz,i,j,x,y,?_,?_,?_⟩
  · simp only [initial]
  · simp only [initial]
  · intro l
    have t := (joined u v e w).scalar_pair (safe_ray u e w) (safe_ray v e w) l
    simp only [relative,bodies,m.body_pair]
    exact t

theorem translate (u : Sol m k a b H) {c : Point} (v : Sol m k a c H')
    (e : Scales m k d ν) (w : σ^2=1) (l : ℝ) (h : c = b + l • A m a) :
    EndShift.move m (bodies m (stretch d ν (entry m k a b H σ)))
      (bodies m (stretch d ν (entry m k a c H' σ))) := by
  have n : k ≠ 0 := by
    intro z
    have hg := m.hG
    rw [e.coupling,z,zero_mul,zero_mul] at hg
    exact lt_irrefl _ hg
  have j : c = alter m k a b (-l/k) := by
    rw [h,alter,mul_div_cancel₀ _ n,neg_smul,sub_neg_eq_add]
  rw [j] at v ⊢
  exact step u v e w

end
end Three.TailPair
