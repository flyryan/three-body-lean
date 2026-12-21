module

public import LineGram.Form

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {m U : Col} {v : Cov}

lemma total_pos (p : ∀ i,0<m i) : 0<total m :=
  sum_pos (fun i _=>p i) univ_nonempty

lemma squares (m U : Col) :
    total m*G m U U = ∑ i,m i*(total m*U i-centre m U)^2 := by
  let a:=total m
  let b:=centre m U
  have z (i : Label) : m i*(total m*U i-centre m U)^2 =
      a^2*(m i*U i*U i)-2*a*b*(m i*U i)+b^2*m i := by
    unfold a b
    ring1
  simp only [z,sum_add_distrib,sum_sub_distrib,←mul_sum]
  change total m*G m U U=a^2*work m U U-2*a*b*centre m U + b^2*total m
  unfold G a b
  ring1

def Varies (U : Col) := ∃ i j, U i≠U j

lemma varies (f : Flat v) (n : v U≠0) : Varies U := by
  by_contra h
  unfold Varies at h
  push Not at h
  apply n
  exact (congrArg v (funext (fun i=>h i 0))).trans (f _)

lemma positive (p : ∀ i,0<m i) (d : Varies U) : 0<G m U U := by
  have t:=total_pos p
  have e : ∃ i,total m*U i-centre m U≠0 := by
    by_contra! w
    obtain ⟨i,j,n⟩:=d
    exact n (mul_left_cancel₀ t.ne' ((sub_eq_zero.mp (w i)).trans (sub_eq_zero.mp (w j)).symm))
  obtain ⟨i,g⟩:=e
  apply pos_of_mul_pos_right _ t.le
  rw [squares]
  exact sum_pos' (fun j _=>mul_nonneg (p j).le (sq_nonneg _))
    ⟨i,mem_univ i,mul_pos (p i) (sq_pos_of_ne_zero g)⟩

lemma indicated (p : ∀ i,0<m i) (f : Flat v) (n : v U≠0) : 0<G m U U :=
  positive p (varies f n)

end

end LineGram
