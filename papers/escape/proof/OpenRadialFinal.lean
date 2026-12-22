import OpenRadialEntry

/-! A single four-reading expansion valid at every edge of the selected triangle. -/
namespace Three.OpenRadial
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma corrected (p : Apart v) (e : Ahead v q) (a : Shape v q) (Y : Point) :
    diff v q .z Y = row v q .z Y := by
  have n := (e .z).ne'
  have k : radial v q .z Y=0 := by rw [radial_apply,a.axial,zero_dot,zero_div]
  have r : ExitImpulse.tilt v q .z=0 := by
    rw [OpenTilt.tilt p e,OpenHeights.flat p a.axial,mul_zero]
  have b : short v q .z Y=0 := by
    rw [short_apply,a.axial,smul_zero,neg_zero,k,zero_smul,sub_zero]
  rw [row,r,zero_smul,b,smul_zero,zero_add,zero_add,last_apply,
    diff,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    a.axial,smul_zero,add_zero,rate p e a,OpenImpulse.factor,OpenHeights.equal p e a.axial,
    scalar _ n]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

theorem all (p : Apart v) (e : Ahead v q) (a : Shape v q) (i : Edge) (Y : Point) :
    diff v q i Y = row v q i Y := by
  by_cases h : i=.z
  · subst i
    exact corrected p e a Y
  rw [OpenTilt.diff_eq p e (OpenHeights.height p (a.both i h)).ne',row,last,ite_eq_right h]
  rfl

end
end Three.OpenRadial
