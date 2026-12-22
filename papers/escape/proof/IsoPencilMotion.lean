import IsoPencilEnergy

/-! These initially collinear starts leave the line and have genuinely changing lengths. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma symmetry (a : m.m₁=m.m₂) (h t : ℝ) :
    Match m .x {launch m h t} := by
  refine ⟨?_,?_,?_⟩
  · exact a
  · intro r i
    obtain rfl:=Set.mem_singleton_iff.mp i
    change RealPhase.dist (start m h).pair .y=RealPhase.dist (start m h).pair .z
    rw [Triple.dist_y,Triple.dist_z,(lengths m h).2.1,(lengths m h).2.2]
  intro r i
  obtain rfl:=Set.mem_singleton_iff.mp i
  change Radial.radial (launch m h t) .y=Radial.radial (launch m h t) .z
  rw [Radial.radial,Radial.radial,Triple.ey,Triple.ey,Triple.ez,Triple.ez]
  norm_num [dot3,launch,start,speed]

lemma unequal (m : Data) (h t : ℝ) : ¬IsoEqual.test (launch m h t) := by
  intro e
  have d:=e.1 .x .y
  change RealPhase.dist (start m h).pair .x=RealPhase.dist (start m h).pair .y at d
  rw [Triple.dist_x,Triple.dist_y,(lengths m h).1,(lengths m h).2.1] at d
  linarith [deep m h]

lemma leaving (m : Data) (h t : ℝ) : ¬AlongLine (launch m h t) := by
  intro i
  have d:=congrFun i.2.2 2
  have b:=deep m h
  have c:=moving m h t
  have u:=m.h₁
  have v:=m.h₃
  have j : 2*m.m₁*rate m h t+m.m₃*rate m h t>0:=by positivity
  norm_num [launch,start,speed,Ruler.x,Ruler.y,cross,Triple.pair,pack] at d
  exact d.elim b.ne' j.ne'

end
end Three.IsoPencil
