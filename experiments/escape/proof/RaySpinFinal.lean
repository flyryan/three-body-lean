import RaySpinRead

/-! Every other admitted launch with the same nonzero angular vector has a visible displacement. -/
namespace Three.RaySpin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed RayRows FlightSpin
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {l U : V ℝ} {E : ℝ}

lemma span (a : e ⋆₃ e=1) (k : ∀ l : V ℝ,l ⋆₃ e=0 → l ⋆₃ U=0) :
    U=(U ⋆₃ e) • e := by
  let l := U-(U ⋆₃ e) • e
  have j : l ⋆₃ e=0 := by unfold l; rw [sub_dot,mul_dot,a,mul_one,sub_self]
  have z : l=0 := by
    by_contra u
    have q:=norm_positive u
    have f : l ⋆₃ l = 0 := by
      change l ⋆₃ (U-(U ⋆₃ e) • e)=0
      rw [dot_sub,dot_mul,k l j,j,mul_zero,sub_zero]
    exact q.ne' f
  exact sub_eq_zero.mp z

lemma components (a : e ⋆₃ e=1) (k : ¬escapes e b) (i : Edge) :
    edgeAt b i = (edgeAt b i ⋆₃ e) • e := by
  apply span a
  intro l j
  have u : ¬active l b:=fun t=>k ⟨l,j,t⟩
  unfold active RayFrame.pos at u
  push Not at u
  cases i
  · exact u.1
  · exact u.2
  rw [at_z,dot_add,u.1,u.2,add_zero]

theorem visible (l : r∈m.shell E ℓ) (sc : Scales m g d 1)
    (p : Sol m g v b H) (k : ready m r n g d v b H)
    (w : Ordered v e x y) (j : ℓ≠0) :
    escapes e b := by
  by_contra r
  have u (i : Edge) : edgeAt b i ×₃ edgeAt v i = 0 := by
    rw [components w.unit r i,w.edge,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]
  have f:=(intercept l sc p k).symm
  simp only [FlightSpin.edges,u,smul_zero,add_zero] at f
  exact j ((smul_eq_zero.mp f).resolve_left m.mass_pos.ne')

end
end Three.RaySpin
