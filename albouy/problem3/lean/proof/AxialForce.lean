import AxialStill

/-! In an isosceles state the two Newtonian accelerations are parallel to
their corresponding axes, for any of the three choices of base. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}

def slope (m : Data) (t : Edge) (q : Triple) (j : Bool) :=
  let l := RealPhase.dist q.pair (left t)
  let d := RealPhase.dist q.pair t
  if j then -(2*twin m t+apex m t)*m.G/l^3
  else -(2*twin m t*m.G/d^3+apex m t*m.G/l^3)

set_option maxHeartbeats 800000 in
lemma acceleration (v : twin m t=Jacobi.opposite m (right t))
    {q : Triple} (w : RealPhase.dist q.pair (left t)=RealPhase.dist q.pair (right t)) (j) :
    axis t j (m.acceleration q).pair=slope m t q j • axis t j q.pair := by
  funext i
  cases t <;> cases j <;>
    simp only [axis,B,H,sides,slope,twin,apex,left,right,Jacobi.opposite,Triple.dist_x,
      Triple.dist_y,Triple.dist_z,Bool.false_eq_true,↓reduceIte] at v w ⊢ <;>
    simp only [Data.acceleration,Triple.pair,pack,Sum.elim_inl,Sum.elim_inr,
      Function.comp_apply,Data.pull,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      Pi.add_apply,Pi.neg_apply,v,w] <;> ring

theorem Match.accel (x : Match m t S) (i : r∈S) (j) :
    axis t j r.1.pair ×₃ axis t j (m.acceleration r.1).pair=0 := by
  rw [acceleration x.mass (x.dist r i),cross_scaled,cross_self,smul_zero]

end
end Three.Axial
