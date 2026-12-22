import NormalDiffFactor

/-! Only the first variation of the normal components survives at a planar baseline. -/
namespace Three.NormalDiff
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def part (m : Data) (v : Point) (g : ℝ) (i : Edge) (x : Point) :=
  OpenImpulse.factor v x i*ImpulseSieve.area (OpenImpulse.U m v g x) v i + response m v g i x*ImpulseSieve.area x v i

def coefficient (m : Data) (v x b : Point) (g : ℝ) (i : Edge) :=
  OpenImpulse.factor v x i*variation m v x b g i + response m v g i x*ImpulseSieve.area b v i

lemma term (w : Window v) (d : HasDerivAt X Y t) (a : Ahead v (X t))
    (p : Shape v (X t) l k) (m : Data) (g : ℝ) (i : Edge) :
    HasDerivAt (fun s=>part m v g i (X s)) (coefficient m v (X t) Y g i) t := by
  have r:=OpenImpulse.factor_rate w.apart a d i
  have j:=(regular w a m g i).hasFDerivAt.comp_hasDerivAt t d
  have u:=NormalPull.edge_rate (OpenImpulse.derivative w.apart a d m g) v i
  have y:=NormalPull.edge_rate d v i
  have h:=(r.mul u).add (j.mul y)
  simp only [Function.comp_apply,flat_U p,p.flat,mul_zero,zero_add,NormalPull.linear p] at h
  exact h

def output (m : Data) (v x b : Point) (g : ℝ) (i : Edge) :=
  row m v g i (coefficient m v x b g)

theorem computed (w : Window v) (d : HasDerivAt X Y t) (a : Ahead v (X t))
    (p : Shape v (X t) l k) (m : Data) (g : ℝ) (i : Edge) :
    HasDerivAt (fun s=>ImpulseSieve.area (OpenRegular.field m v g (X s,OpenImpulse.U m v g (X s))) v i)
      (-output m v (X t) Y g i) t := by
  have e (s : ℝ) :
      ImpulseSieve.area (OpenRegular.field m v g (X s,OpenImpulse.U m v g (X s))) v i =
        -row m v g i (fun j=>part m v g j (X s)) := by
    change NormalPull.project v i (-(DU m v g (X s) (OpenImpulse.U m v g (X s))))=_
    rw [map_neg]
    exact congrArg Neg.neg (read_DU m v (X s) (OpenImpulse.U m v g (X s)) g i)
  simp only [e]
  have b (j : Edge) := (term w d a p m g j).const_mul (-(ExitColumn.wt v g j*coupling m i j))
  exact (((b .x).add (b .y)).add (b .z)).neg
end
end Three.NormalDiff
