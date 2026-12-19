module

public import Horizon.SpectralMass

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

lemma Marks.portion_ne (h : Marks m u x y z k) (t : mixed (chart m u i j)) :
    portion m u (chart m u i j) y z (i,j)≠0 := by
  obtain ⟨a,d⟩ := (h.straddle i j).mp t
  have v : j≠i := by intro e; apply a;rw [e,jump,sub_self]
  have f := len_pos (sub_ne_zero.mpr (h.apart _ _ v))
  simp only [portion,interaction,groupK,grav,ite_true,ne_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h.mass i).ne'
    (mul_ne_zero (h.mass j).ne' (pow_ne_zero _ (inv_ne_zero f.ne')))) d) a

lemma Marks.group_nz (h : Marks m u x y z k) (ij : i<j)
    (t : mixed (chart m u i j)) : act (groupK m u (chart m u i j)) y≠0 := by
  have w := overlap_act h.mass (group_fair m u (chart m u i j)) y y
  have p : 0<∑ a∈Axis.pairs, portion m u (chart m u i j) y y a := by
    refine sum_pos' ?_ ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij⟩,?_⟩
    · rintro ⟨l,o⟩ _
      by_cases a : chart m u l o=chart m u i j
      · exact h.weight a
      simp [portion,interaction,groupK,a]
    have a := h.weight (i:=i) (j:=j) rfl
    refine lt_of_le_of_ne a (Ne.symm ?_)
    have f := h.portion_ne t
    simp only [portion,interaction,ne_eq,mul_eq_zero] at *
    tauto
  intro e
  rw [e] at w
  have d : overlap m y 0=0 := by
    rw [←zero_smul ℝ y,overlap_mul,zero_mul]
  rw [d,eq_neg_iff_add_eq_zero,zero_add] at w
  exact p.ne' w

theorem Marks.perpendicular (h : Marks m u x y z k) : overlap m y x=0 := by
  obtain ⟨i,j,b,w⟩ := h.active
  obtain ⟨c,f⟩ := h.groups _ (listed m u i j) w
  have r : c≠0 := fun e => h.group_nz b w (by rw [f,e,zero_smul])
  have p := overlap_act h.mass (group_fair m u (chart m u i j)) x y
  rw [f,overlap_mul,overlap_symm] at p
  exact (mul_eq_zero.mp (p.trans (neg_eq_zero.mpr (h.cross_eq i j w)))).resolve_left r

end Horizon
