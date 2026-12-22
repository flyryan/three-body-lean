import OutwardLevel

/-! Exact rational data, including the centered state and the physical
energy and angular vector of the comparison level. -/
namespace Three.Outward.Example
noncomputable section
open RealPhase RealPhase.Data ImpulseSieve

def m : Data := ⟨1,2,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def q : Point := pack ![3,0,0] ![-3,4,0]
def v : Point := pack ![30,0,0] ![-30,40,30]

def P : Triple := ⟨![-1,-2,0], ![2,-2,0], ![-1,2,0]⟩
def V₀ : Triple := ⟨![-10,-20,-15], ![20,-20,-15], ![-10,20,15]⟩

theorem passes : Test m q v (5/2) 3 := by
  refine ⟨⟨by norm_num,by norm_num,by norm_num [m,mass],?_⟩,?_,?_,?_⟩
  · intro e
    cases e
    · exact ⟨0,by norm_num [q,v,at_x,pack]⟩
    · exact ⟨1,by norm_num [q,v,at_y,pack]⟩
    · exact ⟨1,by norm_num [q,v,at_z,at_y,at_x,pack]⟩
  · constructor <;> norm_num [v,at_x,at_y,pack]
  · norm_num [q,v,pole,cross,dot3,at_x,at_y,pack]
  intro e
  cases e <;> norm_num [Axial.left,Axial.right,speed,norm2,dot3,q,at_z,at_y,at_x,pack]

theorem positions : m.body q = P := by
  apply Triple.ext <;> funext i <;> fin_cases i <;>
    norm_num [m,body,mass,q,P,pack,at_x,at_y]

theorem velocities : m.body v = V₀ := by
  apply Triple.ext <;> funext i <;> fin_cases i <;>
    norm_num [m,body,mass,v,V₀,pack,at_x,at_y]

theorem spin : m.angular P V₀ = ![180,90,0] := by
  funext i
  fin_cases i <;> norm_num [m,angular,P,V₀,cross]

theorem conserved : m.energy P V₀ = 148343/60 := by
  have x : Real.sqrt 9 = 3 := by rw [show (9:ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have y : Real.sqrt 25 = 5 := by rw [show (25:ℝ) = 5^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have z : Real.sqrt 16 = 4 := by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [energy,kinetic,potential,m,P,V₀,len,dot3,x,y,z]

theorem shell_eq : level m q v = m.shell (148343/60) ![180,90,0] := by
  rw [level,positions,velocities,spin,conserved]

theorem determining : Trace.hull m (P,V₀) = m.shell (148343/60) ![180,90,0] := by
  rw [← positions,← velocities,passes.hull,shell_eq]

end
end Three.Outward.Example
