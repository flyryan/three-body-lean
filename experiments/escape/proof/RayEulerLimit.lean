import RayLabelsFinal

/-! A constant directed configuration ratio survives passage to the limiting velocities. -/
namespace Three.RayEuler
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle LineShape
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 

lemma limit (j : ∀ᶠ t in atTop,t∈I)
    (l : Tendsto (fun z=>z⁻¹ • (p z).pair) atTop (𝓝 b))
    (h : ∀ z∈I,Ruler.y (p z).pair=t • Ruler.x (p z).pair) :
    Ruler.y b=t • Ruler.x b := by
  funext i
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp l (Sum.inr i))
    ((tendsto_pi_nhds.mp l (Sum.inl i)).const_mul t)
  filter_upwards [j] with z k
  have a:=(congrFun (h z k) i)
  change z⁻¹ * Ruler.y (p z).pair i = t * (z⁻¹ * Ruler.x (p z).pair i)
  rw [show Ruler.y (p z).pair i=t*Ruler.x (p z).pair i from a,mul_left_comm]

theorem scale (k : Ruler.central m t) (d : Ruler.y b=t • Ruler.x b) :
    ∃ u : ℝ, PathForce.A m b=u • b := by
  have y : Ruler.y (m.body b).pair=t • Ruler.x (m.body b).pair := by rw [body_pair,d]
  let c:=Ruler.factor m (Ruler.x b)*Ruler.leftForce m t
  obtain ⟨p,q⟩:=Ruler.direct m y
  rw [body_pair] at p q
  have h : (m.acceleration (m.body b)).pair=c • b := by
    funext i
    cases i with
    | inl i => exact congrFun p i
    | inr i =>
      change Ruler.y (m.acceleration (m.body b)).pair i = c*Ruler.y b i
      rw [q,d,k.2.2]
      simp only [c,Pi.smul_apply,smul_eq_mul]
      ring
  rw [PathForce.physical,body_pair] at h
  refine ⟨m.G⁻¹*c,?_⟩
  rw [←smul_smul,←h,inv_smul_smul₀ m.hG.ne']

end
end Three.RayEuler
