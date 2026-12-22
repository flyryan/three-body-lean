import AxialMetrics

/-! Writing angular momentum in each of the three choices of axes. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}

lemma sub_cross {A : Type} [CommRing A] (a b c : V A) :
    (a-b) ×₃ c=a ×₃ c-b ×₃ c := by
  rw [cross_flip,cross_diff,neg_sub,cross_flip c b,cross_flip c a,neg_sub_neg]

def wedge (m : Data) (q v : Point) :=
  (m.m₁*m.m₂) • (sides q .x ×₃ sides v .x)+
  (m.m₂*m.m₃) • (sides q .y ×₃ sides v .y)+
  (m.m₁*m.m₃) • (sides q .z ×₃ sides v .z)

lemma absolute (m : Data) (q v : Triple) :
    wedge m q.pair v.pair=m.mass • m.angular q v-
      ((m.m₁ • q.a+m.m₂ • q.b+m.m₃ • q.c) ×₃ (m.m₁ • v.a+m.m₂ • v.b+m.m₃ • v.c)) := by
  simp only [wedge,edge,Triple.ex,Triple.ey,Triple.ez,Data.mass,Data.angular,sub_cross,cross_diff,
    cross_sum,sum_cross,cross_scaled,scaled_cross]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def a (m : Data) (t) := 2*twin m t*twin m t+twin m t*apex m t
def b (m : Data) (t) := twin m t*apex m t
lemma bpos (m : Data) (t) : 0<b m t := mul_pos (positive _ _) (positive _ _)
lemma apos (m : Data) (t) : 0<a m t :=
  add_pos (mul_pos (mul_pos zero_lt_two (positive _ _)) (positive _ _)) (bpos _ _)

lemma diagonal (n : twin m t=Jacobi.opposite m (right t)) (q v : Point) :
    (2:ℝ) • wedge m q v=
      a m t • (B t q ×₃ B t v)+b m t • (H t q ×₃ H t v) := by
  funext i
  cases t <;>
    simp only [a,b,twin,apex,left,right,Jacobi.opposite,B,H,sides,wedge,cross_sum,
      sum_cross,sub_cross,cross_diff,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Pi.sub_apply] at n ⊢ <;> rw [n] <;> ring

lemma balance (p : r∈m.shell h 0) (n : twin m t=Jacobi.opposite m (right t)) :
    a m t • (B t r.1.pair ×₃ B t r.2.pair)+b m t • (H t r.1.pair ×₃ H t r.2.pair)=0 := by
  have z := p.1.2.1
  unfold Centered at z
  rw [←diagonal n,absolute,p.2.2,z,zero_cross,smul_zero,sub_zero,smul_zero]

end
end Three.Axial
