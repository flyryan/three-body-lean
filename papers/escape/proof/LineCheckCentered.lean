import LineAllFinal
/- The all-energy conclusion is nonvacuous on a concrete negative-energy ordinary arc.
   The two rates vanish at release but the gap ratio cannot stay constant. -/
namespace Three.IndependentLinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace
open Ruler Axial LineShape LineOrbit LineLaunch
def grav : Data := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def ray (s : ℝ) : V ℝ := ![s,0,0]
def state : Snapshot :=
  (⟨ray (-4/3),ray (-1/3),ray (5/3)⟩,⟨0,0,0⟩)
theorem state_valid : grav.Valid state := by
  constructor
  · refine ⟨?_,?_,?_⟩ <;> intro q <;> have a := congrFun q 0 <;> norm_num [state,ray] at a
  constructor <;> unfold Centered <;> funext i <;> fin_cases i <;> norm_num [grav,state,ray]

theorem facts :
    grav.energy state.1 state.2 = -11/6 ∧
    leftForce grav 2= -67/36 ∧ rightForce grav 2=7/18 ∧
    ¬ LineLaunch.test grav state ∧ AlongLine state := by
  have g : ratio state.1.pair = 2 := by
    norm_num [ratio,Ruler.x,Ruler.y,Triple.pair,pack,state,ray,dot3]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have f : Real.sqrt 9=3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    have g4 : Real.sqrt 4=2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    norm_num [energy,Data.kinetic,Data.potential,len,grav,state,ray,dot3,f,g4]
  · norm_num [grav,leftForce,unitForce]
  · norm_num [grav,rightForce,unitForce]
  · simp only [LineLaunch.test,g]
    norm_num [central,leftForce,rightForce,unitForce,grav]
  · refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
      norm_num [area,Ruler.x,Ruler.y,Triple.pair,pack,state,ray,cross]

theorem sample :
    ∃ I p v, grav.CartesianMotion I p v ∧ (0:ℝ)∈I ∧ (p 0,v 0)=state ∧
      (∀ t∈I, area (p t,v t)=0) ∧ ¬SingleShape (arc I p v) ∧
      equationsOf (arc I p v)=equationsOf (chamber grav (-11/6) state) ∧
      ¬algebraicRates (arc I p v) := by
  obtain ⟨⟨I,p,v,t,a,m⟩,all⟩ := LineAll.decide_line state_valid
  obtain ⟨q,b,f⟩ := all m t a
  obtain ⟨e,_,_,r,h⟩ := facts
  obtain ⟨_,_,_,s,u⟩ := f r h
  rw [e] at s
  exact ⟨I,p,v,m,t,a,q.mpr (.inr h),mt b.mp r,s,u⟩
#print axioms sample
end
end Three.IndependentLinear
