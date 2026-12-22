import NormalPullColumns

/-! Eliminate terms with zero normal displacement in the unperturbed configuration. -/
namespace Three.NormalPull
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def variation (m : Data) (v x b : Point) (g : ℝ) (i : Edge) :=
  row m v g i (fun j => OpenImpulse.factor v x j*ImpulseSieve.area b v j)

lemma flat_U (p : Shape v x l k) (m : Data) (g : ℝ) (i : Edge) :
    ImpulseSieve.area (OpenImpulse.U m v g x) v i = 0 := by
  rw [read_U]
  simp only [row,tri,p.flat,mul_zero,add_zero]

lemma linear (p : Shape v x l k) (m : Data) (g : ℝ) (b : Point) (i : Edge) :
    ImpulseSieve.area (DU m v g x b) v i=variation m v x b g i := by
  rw [read_DU]
  simp only [variation,p.flat,mul_zero,add_zero]

lemma sum (b v : Point) : ImpulseSieve.area b v .z = ImpulseSieve.area b v .x + ImpulseSieve.area b v .y := by
  rw [ImpulseSieve.area,at_z,dot_add]
  rfl

theorem edge_rate (d : HasDerivAt X Y t) (v : Point) (i : Edge) :
    HasDerivAt (fun s => ImpulseSieve.area (X s) v i) (ImpulseSieve.area Y v i) t :=
  (project v i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
end
end Three.NormalPull
