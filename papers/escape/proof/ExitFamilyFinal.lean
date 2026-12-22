import ExitFamilyResidual

/-! The two powers of the coupling and the force on the zero slice. -/
namespace Three.ExitFamily
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {R : ℝ→Point}


theorem read (a : 0<t) :
    ExitDirection.remainder m v g 1 (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s) =
    t^2 • divided m g v b q h t s := by
  rw [ExitDirection.physical _ _ _ _ _ a,remove,divided,sq,mul_smul,
    smul_inv_smul₀ a.ne']

theorem base (p : Scalene v) (d : δ≠0)
    (c : TailChart.Branch m v (offset m v δ) h) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, gap m g v b (offset m v δ) h 0 s=0 ∧
      integrand m g v b (offset m v δ) h 0 s =
      response (table m v (offset m v δ) g) (radius v (offset m v δ))
        (center v (offset m v δ)) s := by
  filter_upwards [first_rate p d c g b] with s a
  rw [gap,integrand,a,sub_self,X_zero]
  exact ⟨rfl,along_C p _ _ _ _⟩

theorem displacement (p : Scalene v) (d : δ≠0) (m : Data) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt (ExitFlight.change m g v b (TailChart.drive m 0 v (offset m v δ)))
      (impulse (table m v (offset m v δ) g) (radius v (offset m v δ))
        (center v (offset m v δ)) s) s := by
  filter_upwards [ExitFlight.correction_ode (ExitFlight.solution (safe p m d) m) g b,
    initial p d m g] with s a z
  rw [←along_U p,←z]
  exact a.1

end
end Three.ExitFamily
