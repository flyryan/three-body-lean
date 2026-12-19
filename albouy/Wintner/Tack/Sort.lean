module

public import Tack.Model

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma rearrange (Y : Label→ℝ) (v : ∃ i j,Y i≠Y j) :
    ∃ a b c d, All a b c d ∧ Y a≤Y b ∧ Y b≤Y c ∧ Y c≤Y d ∧ Y a<Y d := by
  obtain ⟨a,_,p⟩ := Finset.exists_min_image Finset.univ Y Finset.univ_nonempty
  obtain ⟨d,_,q⟩ := Finset.exists_max_image Finset.univ Y Finset.univ_nonempty
  have L (i : Label) := p i (Finset.mem_univ i)
  have R (i : Label) := q i (Finset.mem_univ i)
  have w : Y a<Y d := by
    obtain ⟨i,j,h⟩ := v
    by_contra! r
    exact h (by linarith [L i,L j,R i,R j])
  have e : a≠d := fun h=>w.ne (congrArg Y h)
  have u : ∃ b,b≠a ∧ b≠d := by
    obtain ⟨i,j,_,h⟩ := All.fill a
    by_cases f : i=d
    · exact ⟨j,h.ik.symm,f ▸ h.jk.symm⟩
    exact ⟨i,h.ij.symm,f⟩
  obtain ⟨b,f,g⟩ := u
  obtain ⟨c,h⟩ := All.complete f.symm e g
  rcases le_total (Y b) (Y c) with t|t
  · exact ⟨a,b,c,d,h.last,L _,t,R _,w⟩
  exact ⟨a,c,b,d,h.last.mid,L _,t,R _,w⟩

lemma Diagram.signs (D : Diagram m X Y) (l : All a b c d)
    (ab : Y a≤Y b) (bc : Y b≤Y c) (cd : Y c≤Y d) (w : Y a<Y d) : Y a<0 ∧ 0<Y d := by
  have v := l.sum (fun i=>m i*Y i)
  rw [D.mean] at v
  constructor
  · by_contra! h
    linarith [mul_pos (D.mass d) (h.trans_lt w),
      mul_nonneg (D.mass a).le h,mul_nonneg (D.mass b).le (h.trans ab),
      mul_nonneg (D.mass c).le ((h.trans ab).trans bc)]
  by_contra! h
  linarith [mul_neg_of_pos_of_neg (D.mass a) (w.trans_le h),
    mul_nonpos_of_nonneg_of_nonpos (D.mass d).le h,
    mul_nonpos_of_nonneg_of_nonpos (D.mass c).le (cd.trans h),
    mul_nonpos_of_nonneg_of_nonpos (D.mass b).le ((bc.trans cd).trans h)]

end Tack
