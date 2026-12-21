module

public import LinePath.Orders

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical

open LineCensus (draw radial Steady defect scaled enclosure Chamber)
variable {m Y Z : Vec ℝ} {x y l r : ℝ}

def step (Y : Vec ℝ) := (Y 1-Y 0)/2
def atSite (Y : Vec ℝ) (i : Label) := (Y i-Y 0)/step Y

lemma mean_pull (m : Vec ℝ) (x y : ℝ) (i : Label) :
    LineGuard.pull x y (mass m) i = draw m (sites x y) i / factor m := by
  rw [LineGuard.pull,draw,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [radial,mass,div_eq_mul_inv,←inv_pow]
  ring

lemma centered (p : ∀ i, 0<m i) (a : Balanced (mass m) x y l) :
    Steady m (sites x y) (l*factor m) := by
  have n : factor m≠0:=div_ne_zero (p 0).ne' (by norm_num)
  have e (i : Label) := a i
  simp only [mean_pull,←sub_div,div_eq_iff n] at e
  intro i j
  unfold defect
  linear_combination e i-e j

def Normal (m Y : Vec ℝ) := StrictMono Y ∧ ∀ i,defect m Y 1 i=0

lemma normalize (p : ∀ i,0<m i) (i : 2<x) (j : x<y) (b : Balanced (mass m) x y l) :
    ∃ Y : Vec ℝ, Normal m Y ∧ atSite Y 2=x ∧ atSite Y 3=y ∧
      step Y ^ 3 / factor m=l := by
  let X:=sites x y
  have h : StrictMono X := LineOpen.increasing i j
  have n : factor m≠0:=div_ne_zero (p 0).ne' (by norm_num)
  have a := centered p b
  have u := a.positive p h.injective
  obtain ⟨r,hr,e⟩ : ∃ r:ℝ,0<r ∧ r^3=l*factor m :=
    ⟨_,Real.rpow_pos_of_pos u (↑(3:ℕ):ℝ)⁻¹,Real.rpow_inv_natCast_pow u.le (by decide)⟩
  let z:=-draw m X 0/r^2
  let Y : Vec ℝ := fun i=>r*X i+z
  have hY : StrictMono Y:=fun _ _ d=>add_lt_add_left (mul_lt_mul_of_pos_left (h d) hr) _
  have steady : Steady m Y 1 := a.rescale hr (by rw [one_mul,e])
  have y0 : defect m Y 1 0=0 := by
    unfold defect Y
    rw [scaled hr]
    change draw m X 0/r^2+1*(r*0+z)=0
    unfold z
    ring
  have ys : step Y=r := by
    change ((r*2+z)-(r*0+z))/2=r
    ring
  refine ⟨Y,⟨hY,fun k=>(steady k 0).trans y0⟩,?_,?_,?_⟩
  · rw [atSite,ys]
    change ((r*x+z)-(r*0+z))/r=x
    field_simp
    ring
  · rw [atSite,ys]
    change ((r*y+z)-(r*0+z))/r=y
    field_simp
    ring
  rw [ys,e,mul_div_cancel_right₀ _ n]

lemma check (p : ∀ i,0<m i)
    (h : ∀ Y, Normal m Y → Pass (mass m) (atSite Y 2) (atSite Y 3)
       (step Y ^ 3 / factor m)) : Checked m := by
  intro x y l i j b
  obtain ⟨Y,a,rfl,rfl,rfl⟩:=normalize p i j b
  exact h Y a

lemma close (p : ∀ i,0<m i) (v : Normal m Y) (z : StrictMono Z)
    (e : ∀ i, |defect m Z 1 i|≤r) (i : Label) : |Y i-Z i|≤r := by
  have s : Chamber Z Y:=fun a b=>z.lt_iff_lt.trans v.1.lt_iff_lt.symm
  have g:=enclosure p s one_pos (δ:=r) (fun i=>by rw [v.2,sub_zero];exact e _) i
  rwa [div_one,abs_sub_comm] at g

end LinePath
