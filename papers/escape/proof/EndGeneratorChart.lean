import FreeImpulseFinal

/-! Values and launch-direction derivatives at zero coupling. -/
namespace Three.EndGenerator
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z p : State} {h : ℝ → State}


def inverse (P : Portal m σ x) (z : Bundle) : Bundle := (z.1,P.W z)

theorem inverse_at (P : Portal m σ x) : AnalyticAt ℝ (inverse P) (0,x) :=
  analyticAt_fst.prod P.anaW

theorem inverse_zero (P : Portal m σ x) : inverse P (0,x)=(0,x) := by simp [inverse,P.W0]

theorem same (P : Portal m σ x) :
    ∀ᶠ p in 𝓝 x, P.c (0,p)=first m σ p := by
  have t : Tendsto (fun p => ((0,p) : Bundle)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (t.eventually P.realization).mono fun _ a => Realizes.zero a

theorem c_zero (P : Portal m σ x) : P.c (0,x)=first m σ x :=
  (same P).self_of_nhds

theorem W_path (P : Portal m σ x) (r : h 0=x) (v : HasDerivAt h z 0) :
    HasDerivAt (fun t => P.W (t,h t)) (z-first m σ x) 0 := by
  let f : ℝ → Bundle := fun t => (t,h t)
  have a : HasDerivAt f ((1:ℝ),z) 0 := (hasDerivAt_id' 0).prodMk v
  have o : f 0=(0,x) := by simp [f,r]
  have b := P.anaW
  rw [←o] at b
  have d := b.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 a
  have i : HasDerivAt (fun t => inverse P (f t)) (1,fderiv ℝ P.W (f 0) (1,z)) 0 :=
    (hasDerivAt_id' 0).prodMk d
  have j := P.anaC
  have b0 : inverse P (f 0)=(0,x) := by rw [o,inverse_zero]
  rw [← b0] at j
  have u := j.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 i
  have g : HasDerivAt (fun t => t • P.c (inverse P (f t))) (first m σ x) 0 := by
    convert! (hasDerivAt_id' (0:ℝ)).smul u using 1
    simp [b0,c_zero]
  have n : Tendsto f (𝓝 0) (𝓝 (0,x)) := o ▸ a.continuousAt
  have t : (fun t => P.W (t,h t)) =ᶠ[𝓝 0] (h - fun t => t • P.c (inverse P (f t))) := by
    filter_upwards [n.eventually P.right] with t ht
    exact eq_sub_iff_add_eq.mpr ht
  exact (v.sub g).congr_of_eventuallyEq t

end
end Three.EndGenerator
