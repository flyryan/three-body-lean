import LaunchChartFinal

/-! Half-orbits through a prescribed launch, with pairwise separation at infinity. -/
namespace Three.OpenFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair LaunchChart Filter Topology Set
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {f g : ℝ → State} {I : Set ℝ}


def Escapes (σ : ℝ) (f : ℝ → State) :=
  (∀ j, Tendsto (fun t => RealPhase.dist (f (σ*t)).1 j) atTop atTop) ∧
  ∃ a, Apart a ∧ Tendsto (fun t => (f (σ*t)).2) atTop (𝓝 a)

def Side (m : Data) (σ : ℝ) (x : State) :=
  ∃ f I, m.Motion I f ∧ EndShift.ray σ I ∧ f 0=x ∧ Escapes σ f

def Both (m : Data) (x : State) :=
  ∃ f, m.Motion univ f ∧ f 0=x ∧ Escapes 1 f ∧ Escapes (-1) f

theorem side {C : State} (s : σ^2=1) (e : Scales m k d ν)
    (r : Realizes m σ (k,x) C) : Side m σ (stretch d ν (x+k • C)) := by
  obtain ⟨H,h,rfl⟩ := r
  let a := top σ x
  let b := base σ x
  refine ⟨run m k a b H σ d ν,_,ordinary h e s,e.ray s,?_,escape h e s,
    (σ*ν) • a,apart_smul (mul_ne_zero (sign_ne s) e.speed.ne') h.away,
    velocity a b H e s⟩
  rw [initial,entry_eq s]

theorem near_side (m : Data) (s : σ^2=1) (f : Clear p) :
    ∀ᶠ z in 𝓝 ((0,p) : Bundle), ∀ d ν, Scales m z.1 d ν → Side m σ (stretch d ν z.2) := by
  obtain ⟨h⟩ := invert m s f
  filter_upwards [h.points] with z hz d ν e
  have g := side s e hz.1
  rw [hz.2] at g
  exact g

theorem Escapes.congr (a : Escapes σ f) (e : ∀ t : ℝ, 0≤t → g (σ*t)=f (σ*t)) :
    Escapes σ g := by
  obtain ⟨d,v,r,u⟩ := a
  refine ⟨fun j => (d j).congr' ?_,v,r,u.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [e t h]
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    rw [e t h]

end
end Three.OpenFlight
