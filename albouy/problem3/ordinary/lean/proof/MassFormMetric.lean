import FreeRankFinal

/-! The mass scalar product on consecutive relative coordinates. -/
namespace Three.MassForm
noncomputable section
open RealPhase PathForce ImpulseBridge Filter Topology
variable {m : Data} {x y q v w : Point} {p z : State} {r t : ℝ}


def pair (m : Data) (x y : Point) : ℝ :=
  (factors m .x * (edgeAt x .x ⋆₃ edgeAt y .x) +
   factors m .y * (edgeAt x .y ⋆₃ edgeAt y .y) +
   factors m .z * (edgeAt x .z ⋆₃ edgeAt y .z)) / m.mass

theorem swap (m : Data) (x y : Point) : pair m x y = pair m y x := by
  unfold pair
  rw [dot_comm (edgeAt x .x),dot_comm (edgeAt x .y),dot_comm (edgeAt x .z)]

theorem plus (m : Data) (x y w : Point) : pair m (x+y) w=pair m x w+pair m y w := by
  simp only [pair,edge_add,add_dot]; ring

theorem times (m : Data) (r : ℝ) (x y : Point) : pair m (r • x) y=r*pair m x y := by
  simp only [pair,edge_smul,mul_dot]; ring

def against (m : Data) (y : Point) : Point →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pair m x y
      map_add' := fun a b => plus m a b y
      map_smul' := fun r a => times m r a y }

theorem against_apply (m : Data) (x y : Point) : against m y x=pair m x y := rfl

theorem minus (m : Data) (x y w : Point) : pair m (x-y) w=pair m x w-pair m y w :=
  map_sub (against m w) x y

theorem zero (m : Data) (x : Point) : pair m 0 x=0 := map_zero (against m x)

theorem neg (m : Data) (x y : Point) : pair m (-x) y= -pair m x y := map_neg (against m y) x

theorem rate {f g : ℝ → Point} (m : Data) (a : HasDerivAt f x 0) (b : HasDerivAt g y 0) :
    HasDerivAt (fun t => pair m (f t) (g t)) (pair m x (g 0) + pair m (f 0) y) 0 := by
  have d (e : Edge) := (ImpulseGeometry.dot_rate (ImpulseGeometry.edge_path a e)
    (ImpulseGeometry.edge_path b e)).const_mul (factors m e)
  convert! (((d .x).add (d .y)).add (d .z)).div_const m.mass using 1
  unfold pair
  ring

theorem linear_rate {f : ℝ → Point} (m : Data) (a : HasDerivAt f x t) (w : Point) :
    HasDerivAt (fun u => pair m (f u) w) (pair m x w) t :=
  (against m w).hasFDerivAt.comp_hasDerivAt t a

end
end Three.MassForm
