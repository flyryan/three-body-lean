import OpenFlightFinal
import ImpulseSieveFinal
import ImpulseIntegerFinal
import ImpulseIntegralFinal

/-! Free-line rank conditions imply escape in either physical direction. -/
namespace Three.FreeRank
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair LaunchChart ImpulseBridge Filter Topology
variable {m : Data} {s t : ℝ} {q v : Point} {p : State}


theorem speed_apart (g : Eligible m p) : Apart p.2 := by
  have a : ImpulseBridge.Good (factors m) (A m) p := g
  intro e
  exact (length_pos_iff _).mpr (a.nonzero e)

theorem shifted (g : Eligible m p) (s : ℝ) : Clear (shiftBy m s p) :=
  ⟨speed_apart (p:=p) g,g.freedom s⟩

theorem clear (g : Eligible m p) : Clear p := by simpa only [shift_zero] using shifted g 0

theorem impact_ne (g : Eligible m p) (e : Edge) (s : ℝ) :
    impact (A m) s e p ≠ 0 := by
  have a : ImpulseBridge.Good (factors m) (A m) p := g
  have y := (ImpulseGeometry.high (a.hi e)).1
  have n : (s+ImpulseGeometry.shift (A m) e p)^2 + ImpulseGeometry.height (A m) e p ≠ 0 :=
    (add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) (a.hi e)).ne'
  intro z
  have v := norm_impact a e s
  rw [z] at v
  exact (mul_ne_zero n y) (by simpa [dot3] using v.symm)

theorem fast (m : Data) (f : Clear p) {d : ℝ} (hd : 0<d) :
    ∀ᶠ ν in atTop, OpenFlight.Global m (launch m d ν p) := by
  have t : Tendsto (fun ν : ℝ => m.G/(d*ν^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop hd)
  filter_upwards [t.eventually (OpenFlight.small m f), eventually_gt_atTop (0:ℝ)] with ν h v
  exact h d ν ⟨hd,v,by field_simp⟩

theorem seed (m : Data) {ν : ℝ} (v : 0<ν) :
    ∀ᶠ d in atTop, OpenFlight.Global m (launch m d ν ImpulseInteger.seed) :=
  OpenFlight.large m (clear (ImpulseInteger.meets m)) v

end
end Three.FreeRank
