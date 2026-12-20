module

public import LineCensus.Maximum

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Set Filter Topology
open scoped Matrix Classical

variable {ι : Type} [Fintype ι] {m X Y : ι→ℝ} {a b c κ δ : ℝ}

def Steady (m X : ι→ℝ) (κ : ℝ) : Prop := ∀ i j,defect m X κ i=defect m X κ j

theorem Steady.positive [Nontrivial ι] (p : ∀ i,0<m i)
    (d : Function.Injective X) (s : Steady m X κ) : 0<κ := by
  obtain ⟨i,_,lo⟩:=Finset.exists_min_image Finset.univ X Finset.univ_nonempty
  obtain ⟨j,_,hi⟩:=Finset.exists_max_image Finset.univ X Finset.univ_nonempty
  have h : X i<X j := by
    obtain ⟨k,r⟩:=exists_ne i
    have f : X i<X k:=(lo k (Finset.mem_univ _)).lt_of_ne (d.ne r.symm)
    exact f.trans_le (hi k (Finset.mem_univ _))
  have left : 0<draw m X i := by
    apply Finset.sum_pos'
    · intro l hl
      have f:=sub_nonneg.mpr (lo l hl)
      exact mul_nonneg (p l).le (div_nonneg f (by positivity))
    refine ⟨j,Finset.mem_univ _,mul_pos (p j) ?_⟩
    rw [radial_pos (sub_pos.mpr h)]
    exact one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr h))
  have right : draw m X j≤0 := by
    refine Finset.sum_nonpos fun l hl => mul_nonpos_of_nonneg_of_nonpos (p l).le ?_
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hi l hl)) (by positivity)
  have v:=s i j
  unfold defect at v
  exact pos_of_mul_pos_left (show 0<κ*(X j-X i) by linarith) (sub_pos.mpr h).le

lemma scaled (hc : 0<c) (m X : ι→ℝ) (b : ℝ) (i : ι) :
    draw m (fun j=>c*X j+b) i=draw m X i/c^2 := by
  rw [draw,draw,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [add_sub_add_right_eq_sub,←mul_sub,radial,radial,abs_mul,abs_of_pos hc,mul_pow]
  simp only [div_eq_mul_inv,mul_inv,←inv_pow]
  calc
    _ = c*(c⁻¹)^3*(m j*(X j-X i)*|X j-X i|⁻¹^3) := by ring
    _ = _ := by rw [show c*(c⁻¹)^3=(c⁻¹)^2 by field_simp];ring

lemma Steady.rescale (h : Steady m Y a) (hc : 0<c) (e : κ*c^3=a) :
    Steady m (fun j=>c*Y j+b) κ := by
  intro i j
  have q:=h i j
  unfold defect at *
  rw [scaled hc,scaled hc]
  rw [←e] at q
  field_simp
  linarith

lemma Steady.shift (p : ∀ i,0<m i) (s : Chamber X Y) (hx : Steady m X κ)
    (hy : Steady m Y κ) (h : 0<κ) (i j : ι) :
    κ*(X i-Y i)=defect m X κ j-defect m Y κ j := by
  apply le_antisymm
  · exact compare p s h (fun k=>by rw [hx k j,hy k j]) i
  have w:= compare p (show Chamber Y X from fun l k=>(s l k).symm) h
    (δ:=defect m Y κ j-defect m X κ j) (fun k=>by rw [hy k j,hx k j]) i
  linarith

theorem unique_line [Nontrivial ι] (p : ∀ i,0<m i)
    (dx : Function.Injective X) (dy : Function.Injective Y) (s : Chamber X Y)
    (hx : Steady m X a) (hy : Steady m Y b) :
    ∃ c d : ℝ,0<c ∧ ∀ i,X i=c*Y i+d := by
  have u:=hx.positive p dx
  have v:=hy.positive p dy
  obtain ⟨r,hr,e⟩ : ∃ r:ℝ,0<r ∧ a*r^3=b := by
    refine ⟨_,Real.rpow_pos_of_pos (div_pos v u) (↑(3:ℕ):ℝ)⁻¹,?_⟩
    rw [Real.rpow_inv_natCast_pow (div_pos v u).le (by decide),mul_div_cancel₀ _ u.ne']
  let Z:=fun i=>r*Y i+(0:ℝ)
  have y : Steady m Z a:=hy.rescale hr e
  have g : Chamber X Z:=by
    intro i j
    simp only [Z,add_zero,mul_lt_mul_iff_right₀ hr,s i j]
  obtain ⟨j⟩:= (inferInstance : Nonempty ι)
  refine ⟨r,X j-r*Y j,hr,fun i=>?_⟩
  apply mul_left_cancel₀ u.ne'
  have f:=(Steady.shift p g hx y u i j).trans (Steady.shift p g hx y u j j).symm
  simp only [Z,add_zero] at f
  linarith

end LineCensus
