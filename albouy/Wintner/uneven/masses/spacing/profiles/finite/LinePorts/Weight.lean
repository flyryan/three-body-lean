module

public import LinePorts.Line

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Finset

abbrev Edge := {i : Label × Label // i.1 ≠ i.2}
abbrev All := Label → Label → ℝ

def edges {T : Type} (a : Label→Label→T) (i : Edge) := a i.val.1 i.val.2

lemma sum_edges (v : All) (z : ∀ i,v i i=0) :
    ∑ i,edges v i = ∑ i,∑ j,v i j := by
  let p (a : Label×Label) := a.1≠a.2
  let w (a : Label×Label) := v a.1 a.2
  have g : ∑ i : {e // ¬p e},w i=0 := by
    apply sum_eq_zero
    rintro ⟨⟨a,b⟩,e⟩ _
    have l : a=b := not_not.mp e
    subst b
    exact z a
  have t:=Fintype.sum_subtype_add_sum_subtype p w
  rw [g,add_zero,Fintype.sum_prod_type] at t
  exact t

def vector (v : Cov) (i : Label) := v (axisAt i)

lemma lift_cov (v : Cov) (A : Col) : v A= ∑ i,vector v i*A i := by
  have h : A= ∑ i,A i • axisAt i := by
    funext j
    simp [axisAt]
  conv => lhs;rw [h,map_sum]
  refine sum_congr rfl fun i _=>?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

namespace Frame
variable (F : Frame)

def weights (m : Col) (v : Cov) :=
  edges (fun i j=>vector v i*Strait.pull m F.X i j)

lemma aggregate (m : Col) (v : Cov) (a : All) :
    takeWith (F.weights m v) (edges a)=v (Strait.mean m F.X a) := by
  let z : All := fun i j=> vector v i*Strait.pull m F.X i j*a i j
  have d : ∀ i,z i i=0 := by intro i;simp [z,Strait.pull]
  rw [lift_cov]
  change ∑ i,edges z i=_
  rw [sum_edges _ d]
  simp only [z,Strait.mean,mul_sum,mul_assoc]

def table (m : Col) : Table Edge ℝ := {
  t := edges (F.slope F.Y)
  s := edges (F.slope F.Z)
  ax := F.weights m F.cx
  ay := F.weights m F.cy
  az := F.weights m F.cz
}

end Frame

end

end LinePorts
