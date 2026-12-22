import RaySpinFinal

/-! A finite set of admissible slopes gives a common local test independent of the chosen family of intercepts. -/
namespace Three.RayLock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RayRegion RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ}

lemma isolate (S : Finset ℝ) (a : ℝ) :
    ∀ᶠ b in 𝓝 a, b ∈ S → b=a := by
  classical
  have h := (S.erase a).finite_toSet.isClosed.isOpen_compl
  have k : a ∈ (↑(S.erase a) : Set ℝ)ᶜ := Finset.notMem_erase _ _
  filter_upwards [h.mem_nhds k] with b j i
  exact by_contra fun e=>j (Finset.mem_erase.mpr ⟨e,i⟩)

lemma readings (r : Ordered v e x y) :
    first v=x ∧ second v=y := ⟨r.length .x,r.length .y⟩

lemma fixed (th : Thin m r E ℓ n) (l : ℓ≠0) (w : Ordered v e x y)
    (irr : Irregular m x y) :
    ∀ᶠ z in 𝓝 v, ∀ (g d : ℝ) (b : Point) (H : Track),
      Scales m g d 1 → Sol m g z b H → ready m r n g d z b H →
      y * first z = x * second z := by
  obtain ⟨S,k⟩:=RayRows.finite m
  obtain ⟨f,j⟩:=readings w
  have t : Tendsto (fun z : Point => RayRegion.first z/RayRegion.second z) (𝓝 v) (𝓝 (x/y)) := by
    rw [←f,←j]
    exact ((RayRegion.continuous .x).tendsto v).div ((RayRegion.continuous .y).tendsto v)
      (show second v≠0 by rw [j];exact w.right.ne')
  filter_upwards [RayRegion.near w irr,t.eventually (isolate S (x/y))] with z p q
  intro g d b H sc s e
  obtain ⟨u,o,y₀⟩:=RayBarrier.locks th sc s e p
  have h:=q (k th sc s e o y₀ (RaySpin.visible th.1 sc s e o l))
  rw [mul_comm y]
  exact (div_eq_div_iff o.right.ne' w.right.ne').mp h

end
end Three.RayLock
