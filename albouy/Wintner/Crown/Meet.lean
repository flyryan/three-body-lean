module

public import Ridge.Answer

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Finset Ridge
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K m : ι → ℝ} {s r t w : ℝ} {a b c d i j k : ι}
local notation "L" => layer X Z r


omit [Fintype ι] in
lemma reach_zero (p : Peak X Y Z r s) (u : Hit X Y Z r s i j)
    (a : Y i<Y k) (b : Y k<Y j) : Hit X Y Z r s i k := by
  have h := p.cut u a b
  have d := p.slope a.ne
  have e := p.slope a.ne'
  have z := p.slope b.ne
  have f := p.slope b.ne'
  have v := u.rate
  rw [abs_of_neg (sub_neg.mpr (a.trans b))] at v
  rw [abs_of_pos (sub_pos.mpr a)] at d
  rw [abs_of_neg (sub_neg.mpr a)] at e
  rw [abs_of_pos (sub_pos.mpr b)] at z
  rw [abs_of_neg (sub_neg.mpr b)] at f
  have g : |Z i-Z k|=s*|Y i-Y k| := by
    rw [abs_of_neg (sub_neg.mpr a)]
    rcases le_total (Z i) (Z k) with r|r <;>
      rcases le_total (Z i) (Z j) with t|t
    all_goals first | rw [abs_of_nonpos (sub_nonpos.mpr t)] at v |
      rw [abs_of_nonneg (sub_nonneg.mpr t)] at v
    all_goals first | rw [abs_of_nonpos (sub_nonpos.mpr r)] |
      rw [abs_of_nonneg (sub_nonneg.mpr r)]
    all_goals linarith
  refine ⟨a.ne,?_,?_,g⟩
  · intro t
    rw [t,sub_self,abs_zero] at g
    exact (mul_pos p.rate (abs_pos.mpr (sub_ne_zero.mpr a.ne))).ne g
  · unfold layer at h
    linarith

lemma attach (f : Chart X Y Z) (p : Peak X Y Z r s) (h : Y a=0) (g : Y k≠0) :
    ∃ i j, Y i≠0 ∧ Y j=0 ∧ Hit X Y Z r s i j ∧ L i=L k := by
  let D := univ.filter fun i=> L i=L k ∧ Y i≠0
  have e (i) : i∈D ↔ L i=L k ∧ Y i≠0 := by simp [D]
  obtain ⟨i,u,q⟩ := D.exists_min_image (fun i=>|Y i|) ⟨k,(e k).mpr ⟨rfl,g⟩⟩
  obtain ⟨z,n⟩ := (e i).mp u
  obtain ⟨c,d,v⟩ := p.chosen
  obtain ⟨j,t,r'⟩ := f.seek v i n
  by_cases l : Y j=0
  · exact ⟨i,j,n,l,t,z⟩
  have b : |Y i|≤|Y j| := q j ((e j).mpr ⟨t.constant.symm.trans z,l⟩)
  rcases n.lt_or_gt with c|c <;> rcases lt_or_gt_of_ne l with d|d
  · rw [abs_of_neg c,abs_of_neg d] at b
    exact False.elim (r'.not_ge (mul_nonneg_of_nonpos_of_nonpos c.le (by linarith)))
  · exact ⟨i,a,n,h,reach_zero p t (h.symm ▸ c) (h.symm ▸ d),z⟩
  · exact ⟨j,a,l,h,reach_zero p t.flip (h.symm ▸ d) (h.symm ▸ c),t.constant.symm.trans z⟩
  · rw [abs_of_pos c,abs_of_pos d] at b
    exact False.elim (r'.not_ge (mul_nonneg c.le (sub_nonneg.mpr b)))

end Crown
