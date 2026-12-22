import KeplerScaleClocks

/-! Transfer a polynomial germ through the rescaled motion, including neighborhoods away from the launch. -/
namespace Three.KeplerScale
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField Sampled Filter Topology
variable {m : Data} {I : Set ℝ} {Q V : ℝ → Triple} {a b s t : ℝ} {r z : Snapshot} {n : ℕ} {c : Fin n → ℝ}


theorem germ (k : 0<a) (d : m.CartesianMotion I Q V) (h : t ∈ times I s c)
    {P : Sampled.Poly n} (u : ∀ᶠ y in 𝓝 t, watch Q V s c y P = 0) :
    ∀ᶠ y in 𝓝 (clock a t),
      watch (backQ a Q) (backV a V) (clock a s) c y (rescale a P) = 0 := by
  have v := motion k d
  have e : Tendsto (fun y : ℝ => a^3*y) (𝓝 (clock a t)) (𝓝 t) := by
    simpa only [clock_cancel k] using
      (show ContinuousAt (fun y : ℝ => a^3*y) (clock a t) by fun_prop).tendsto
  filter_upwards [e.eventually u,(times_open v.op).mem_nhds (dates k h)] with y i w
  have g := record (n:=n) k y (Z:=readings (backQ a Q) (backV a V) (clock a s) c y)
    (fun j => v.apart _ (w j))
  rw [observations k] at g
  exact (DFunLike.congr_fun g P).trans i

theorem product (k : 0<a) {P : Sampled.Poly n}
    (u : Clocks.allValues (WeakRank.level m r) (rescale a P)) :
    Clocks.allValues (WeakRank.level m (change a r)) P := by
  intro t Z h
  have g : ∀ i, change a⁻¹ (Z i) ∈ WeakRank.level m r := fun i => inverse k (h i)
  have z := record k (clock a t) (Z:=change a⁻¹ ∘ Z) (fun i => (g i).1.1)
  rw [clock_cancel k,show change a ∘ (change a⁻¹ ∘ Z) = Z from
    funext fun i => undo k (Z i)] at z
  exact (DFunLike.congr_fun z P).symm.trans (u _ _ g)

end
end Three.KeplerScale
