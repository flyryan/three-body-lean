import FreeTangentLine

/-! Differentiate before evaluating the path, also at the compact endpoint. -/
namespace Three.FreeTangent
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm Filter Topology
variable {m : Data} {σ t : ℝ} {p z : State} {x y v : Point} {r : J}


variable {f : ℝ → State}

theorem fst_rate (e : HasDerivAt f z 0) : HasDerivAt (fun t => (f t).1) z.1 0 :=
  (ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt 0 e

theorem snd_rate (e : HasDerivAt f z 0) : HasDerivAt (fun t => (f t).2) z.2 0 :=
  (ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt 0 e

theorem top_rate (σ : ℝ) (e : HasDerivAt f z 0) :
    HasDerivAt (fun t => top σ (f t)) (top σ z) 0 :=
  (snd_rate e).const_smul σ

theorem U_rate (σ t : ℝ) (e : HasDerivAt f z 0) :
    HasDerivAt (fun u => U σ (f u) t) (U σ z t) 0 :=
  (top_rate σ e).add (((fst_rate e).sub ((top_rate σ e).const_smul (4:ℝ))).const_smul (t^2))

theorem field_rate (m : Data) (s : σ^2=1) (g : Clear (f 0)) (e : HasDerivAt f z 0) :
    HasDerivAt (fun t => field m σ (f t)) (changeField m σ (f 0) z) 0 :=
  (field_at m s g).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 e

theorem sample {h : ℝ → Track} {b : Track} (a : HasDerivAt h b 0) (r : J) :
    HasDerivAt (fun t => view (h t) r) (view b r) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (ContinuousMap.evalCLM (M:=ℝ) ℝ r).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mp a i)

theorem travel (p z : State) : HasDerivAt (fun t : ℝ => p+t • z) z 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add p

theorem rate_identity (m : Data) (s : σ^2=1) (g : Clear p) (z : State) (r : J) :
    jac m (U σ p r) (U σ z r) = jac m (top σ p) (top σ z) +
      (r:ℝ) • view (changeField m σ p z) r := by
  let f : ℝ → State := fun t => p+t • z
  have e : HasDerivAt f z 0 := travel p z
  have h : f 0=p := by simp [f]
  have a : Clear (f 0) := by rwa [h]
  have c := vary m (U_rate σ r e) (a.free s r)
  have b := (vary m (top_rate σ e) (a.free s).away).add
    ((sample (field_rate m s a e) r).const_smul (r:ℝ))
  have d : Tendsto f (𝓝 0) (𝓝 p) := h ▸ e.continuousAt
  rw [h] at c b
  apply c.unique
  exact b.congr_of_eventuallyEq ((d.eventually (near_free m s g)).mono fun _ j =>
    identity m j r)

end
end Three.FreeTangent
