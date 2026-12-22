import ExitDefectFinal

/-! A scalene velocity triangle in each coordinate plane. -/
namespace Three.ExitAxis
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ImpulseGeometry ImpulseSieve RealPhase.Data RealPhase.Data.Frame
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}


def tips (k : Fin 3) : Point :=
  pack (unit (k+1)) ((2:ℝ) • unit (k+2))

lemma pole_value (k : Fin 3) : pole (tips k)=(2:ℝ) • unit k := by
  rw [pole,tips,ImpulseGeometry.left,ImpulseGeometry.right]
  funext j
  fin_cases k <;> fin_cases j <;> norm_num [cross,unit]

lemma speeds (k : Fin 3) :
    speed (tips k) .x=1 ∧ speed (tips k) .y=4 ∧ speed (tips k) .z=5 := by
  unfold ImpulseSieve.speed
  rw [at_z,tips,ImpulseGeometry.left,ImpulseGeometry.right]
  fin_cases k <;> norm_num [norm2,dot3,unit]

theorem scalene (k : Fin 3) : Scalene (tips k) := by
  constructor
  · rw [pole_value]
    intro e
    have r:=congrFun e k
    norm_num [unit] at r
  · obtain ⟨x,y,z⟩:=speeds k
    intro i j d
    cases i <;> cases j <;> first | contradiction | norm_num [x,y,z]

end
end Three.ExitAxis
