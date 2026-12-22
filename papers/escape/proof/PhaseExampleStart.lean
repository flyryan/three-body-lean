import PhaseBaseEnergyFinal

/-! Exact rational Cartesian launch. The common boost and translation are both zero. -/
namespace Three.PhaseExample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum PhaseBaseEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

def data : Data := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def normal : V ℝ := ![0,0,1]
def points : Triple := ⟨![-1/4,0,0],![1/4,0,0],0⟩
def rates : Triple := ⟨![-1,-2,-1],![1,2,-1],![0,0,2]⟩

lemma valid : data.Valid (points,rates) := by
  constructor
  · refine ⟨?_,?_,?_⟩ <;> intro g <;> have u:=congrFun g 0 <;> norm_num [points] at u
  constructor <;> unfold Centered <;> funext i <;> fin_cases i <;>
    norm_num [data,points,rates]

lemma nonzero : normal≠0 := by
  intro h
  have y:=congrFun h 2
  norm_num [normal] at y

lemma pair : twin data .x=Jacobi.opposite data (Axial.right .x) := rfl

lemma coefficients :
    core data .x=1 ∧ flank data .x=4 ∧ toll data .x true normal=1 := by
  norm_num [core,flank,toll,mu,PhaseKinetic.factor,Axial.a,Data.mass,twin,apex,
    data,Axial.left,Jacobi.opposite,normal,dot3]

theorem measured :
    data.kinetic rates=8 ∧ data.potential points=10 ∧ data.angular points rates=normal := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Data.kinetic,data,rates,dot3]
  · norm_num [Data.potential,data,points,len,dot3,Real.sqrt_div]
    have q : Real.sqrt 4=2:=by rw [show (4:ℝ)=(2:ℝ)^2 from by norm_num,Real.sqrt_sq (by norm_num: (0:ℝ)≤2)]
    have v : Real.sqrt 16=4:=by rw [show (16:ℝ)=(4:ℝ)^2 from by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]
    rw [q,v]
    norm_num
  funext i
  fin_cases i <;> norm_num [Data.angular,data,points,rates,cross,normal]

end
end Three.PhaseExample
