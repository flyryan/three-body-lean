import NormalChartFinal

/-! Read the component normal to the limiting plane before summing the three interactions. -/
namespace Three.NormalPull
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def project (v : Point) (i : Edge) : Point →ₗ[ℝ] ℝ where
  toFun y:=ImpulseSieve.area y v i
  map_add' x y:=by rw [ImpulseSieve.area,ImpulseSieve.area,ImpulseSieve.area,PathForce.edge_add,dot_add]
  map_smul' d y:=by rw [ImpulseSieve.area,PathForce.edge_smul,dot_mul,ImpulseSieve.area];rfl

def row (m : Data) (v : Point) (g : ℝ) (i : Edge) (a : Edge → ℝ) :=
  tri fun j=> -(ExitColumn.wt v g j*coupling m i j)*a j

lemma assemble (m : Data) (v : Point) (g : ℝ) (i : Edge) (a : Edge → V ℝ) :
    ImpulseSieve.area (tri fun j=>act m v g j (a j)) v i =
      row m v g i (fun j => pole v ⋆₃ a j) := by
  simp only [ImpulseSieve.area,tri,PathForce.edge_add,dot_add,ExitColumn.edge,dot_mul,row]

lemma piece_area (v x : Point) (i : Edge) :
    pole v ⋆₃ piece v x i = OpenImpulse.factor v x i*ImpulseSieve.area x v i := by
  rw [piece,dot_add,dot_mul,dot_mul,impact_apply,dot_sub,dot_mul,pole_perp]
  simp only [ImpulseSieve.area,mul_zero,sub_zero,zero_add]

lemma diff_area (v x y : Point) (i : Edge) :
    pole v ⋆₃ diff v x i y =
      OpenImpulse.factor v x i*ImpulseSieve.area y v i+rateB v x i y*ImpulseSieve.area x v i := by
  simp only [diff,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    dot_add,dot_mul,pole_perp,impact_apply,dot_sub,mul_zero,sub_zero,zero_add,ImpulseSieve.area]

lemma read_U (m : Data) (v x : Point) (g : ℝ) (i : Edge) :
    ImpulseSieve.area (OpenImpulse.U m v g x) v i =
      row m v g i (fun j => OpenImpulse.factor v x j*ImpulseSieve.area x v j) := by
  rw [OpenImpulse.U,assemble]
  simp only [piece_area]

lemma read_DU (m : Data) (v x y : Point) (g : ℝ) (i : Edge) :
    ImpulseSieve.area (DU m v g x y) v i =
      row m v g i (fun j => OpenImpulse.factor v x j*ImpulseSieve.area y v j+rateB v x j y*ImpulseSieve.area x v j) := by
  have u : DU m v g x y=tri fun j=>act m v g j (diff v x j y) := rfl
  rw [u,assemble]
  simp only [diff_area]
end
end Three.NormalPull
