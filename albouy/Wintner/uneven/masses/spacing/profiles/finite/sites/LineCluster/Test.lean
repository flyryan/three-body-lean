module

public import LineMirror.Menu

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


def loss (a b c : ℝ) :=
  (a+b+c)*(radial a-radial (a+b))+b*radial (a+b+c)

def gain (a b c : ℝ) :=
  (a+b+c)*radial b-b*(radial a+radial (b+c))

def margin (a b : ℝ) := gain a b a

/-- The outer and inner differences of acceleration in a central line
must give the same scale. This identity also holds for signed masses. -/
theorem identity (g : Central m a b c) :
    m 1*gain a b c+m 2*gain c b a=m 0*loss a b c+m 3*loss c b a := by
  obtain ⟨κ,h⟩:=g
  have z : radial 0=0 := by simp [radial]
  have k:=h 1 2
  have l:=h 0 3
  simp only [defect,draw,Label,Fin.sum_univ_four,row,Matrix.cons_val,sub_self,z,
    zero_sub,sub_zero,add_sub_cancel_left,
    show a-(a+b)= -b by ring,
    show a-(a+b+c)= -(b+c) by ring,show a+b-(a+b+c)= -c by ring,
    show a+b+c-a=b+c by ring,radial_neg] at k l
  unfold gain loss
  rw [show c+b+a=a+b+c by ring,add_comm c b,add_comm b a]
  linear_combination (a+b+c)*k-b*l

lemma decreasing (x : 0<a) (y : a≤b) : radial b≤radial a := by
  rw [radial_pos x,radial_pos (x.trans_le y)]
  exact one_div_le_one_div_of_le (sq_pos_of_pos x) (pow_le_pow_left₀ x.le y 2)

lemma loss_pos (x : 0<a) (y : 0<b) (z : 0<c) : 0<loss a b c := by
  have u:=decreasing x (le_add_of_nonneg_right y.le)
  apply add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sub_nonneg.mpr u))
  rw [radial_pos (show 0<a+b+c by positivity)]
  positivity
lemma gain_le (x : 0<a) (y : 0<b) (z : 0<c) (u : a≤d) (w : c≤d) :
    gain a b c ≤ margin d b := by
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_right (by linarith : a+b+c≤d+b+d)
      (show 0≤radial b by rw [radial_pos y];positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add (decreasing x u)
      (decreasing (add_pos y z) (by linarith : b+c≤b+d))) y.le

theorem required (p : ∀ i,0<m i) (x : 0<a) (y : 0<b) (z : 0<c)
    (u : a≤d) (w : c≤d) (g : Central m a b c) : 0<margin d b := by
  by_contra! n
  have t:=add_nonpos (mul_nonpos_of_nonneg_of_nonpos (p 1).le ((gain_le x y z u w).trans n))
    (mul_nonpos_of_nonneg_of_nonpos (p 2).le ((gain_le z y x w u).trans n))
  rw [identity g] at t
  exact (not_le.mpr (add_pos (mul_pos (p 0) (loss_pos x y z))
    (mul_pos (p 3) (loss_pos z y x)))) t

theorem decide (p : ∀ i,0<m i) (x : 0<a) (y : 0<b) (z : 0<c)
    (u : a≤d) (w : c≤d) (n : margin d b≤0) :
    OptionAt m a b c ↔ PairedOrder m ∧ a=c := by
  constructor
  · intro k
    exact (forced p k).resolve_right (fun g=>n.not_gt (required p x y z u w g))
  exact fun s=>(all_gaps p s.1).mpr ⟨x,y,s.2⟩
end

end LineCluster
