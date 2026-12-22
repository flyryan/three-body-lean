import RaySeedFinal

/-! A common orientation on a line is determined by the dot product of two successive edges. -/
namespace Three.RayRegion
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RealPhase.Data.Restriction
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {i : Edge}

abbrev first (v : Point) := RealPhase.dist v .x
abbrev second (v : Point) := RealPhase.dist v .y

lemma continuous (j : Edge) : Continuous (fun v : Point => RealPhase.dist v j) :=
  (ExitVariation.length_cont j).sqrt

lemma inner : Continuous (fun v : Point => edgeAt v .x ⋆₃ edgeAt v .y) := by
  have h (i : Fin 3) := (ExitVariation.edge_cont .x i).mul (ExitVariation.edge_cont .y i)
  exact ((h 0).add (h 1)).add (h 2)

lemma ordered (f : 0<edgeAt v .x ⋆₃ edgeAt v .y) (z : pole v=0) :
    ∃ e, Ordered v e (first v) (second v) := by
  have k : edgeAt v .x ≠ 0 := by
    intro k
    rw [k] at f
    simp [dot3] at f
  obtain ⟨t,h⟩:=tilt_real k z
  have r := norm_positive k
  have j : 0<t := by
    rw [h,dot_mul] at f
    exact pos_of_mul_pos_left f r.le
  have a : 0<first v := Real.sqrt_pos.mpr r
  have s : edgeAt v .x ⋆₃ edgeAt v .x=(first v)^2 := (Real.sq_sqrt r.le).symm
  have l : second v = t*first v := by
    change Real.sqrt (edgeAt v .y ⋆₃ edgeAt v .y) = _
    rw [h,mul_dot,dot_mul,s,←mul_assoc,←sq,←mul_pow,Real.sqrt_sq (mul_pos j a).le]
  refine ⟨(first v)⁻¹ • edgeAt v .x,?_,a,l.symm ▸ mul_pos j a,?_,?_⟩
  · rw [mul_dot,dot_mul,s]
    field_simp
  · rw [smul_inv_smul₀ a.ne']
  rw [l,mul_smul,smul_inv_smul₀ a.ne',←h]

end
end Three.RayRegion
