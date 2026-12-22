import ExitKernelList

/-! The table is constant along the reference flight. Each selected row kills its own velocity. -/
namespace Three.ExitKernel
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


lemma free_radial (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    radial v (line s v q) i=radial v q i := by
  apply LinearMap.ext
  intro Y
  rw [radial_apply,unchanged p,radial_apply]

theorem constant_table (p : Scalene v) (m : Data) (q : Point) (g s : ℝ) :
    table m v (line s v q) g = table m v q g := by
  simp only [table,beta,bend,mirror,short,tall,free_lift p,free_radial p,unchanged p]

theorem selects (p : Scalene v) (m : Data) (q : Point) (g : ℝ) (i : Edge) :
    picks (table m v q g) i (pick m v i) := by
  constructor
  · intro j a l
    rw [table_d]
    exact side p m g (Ne.symm a) (delta_perp p _ _ _)
  rw [table_d,table_a,drive,axial p q (ExitColumn.edge _ _ _ _ _ _),map_zero,map_zero]

end
end Three.ExitKernel
