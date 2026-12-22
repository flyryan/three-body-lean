module

public import LineHinge.Along

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Four (Label)
open LineChart (Frame List4 Y W right left skew solve)
open Finset

namespace Signed

variable {G : Frame}
local notation "π₀" => EqualStep.flip

/-- The signed column of the central pencil has constant force.
The inverse skew matrix is nonsingular, even for signed data. -/
lemma force (G : Frame) (i : Label) : pull G.u G.v G.B i=1 := by
  rw [←G.row,Frame.B,right _ G.pf]

lemma reverse (d : G.v=G.u+2) (i : Label) : G.B (π₀ i)= -G.B i := by
  have v : Function.Injective (skew G.gaps) :=
    Function.LeftInverse.injective (f:=skew G.gaps) (g:=solve G.gaps) (left G.gaps G.pf)
  suffices (fun j=> -G.B (π₀ j))=G.B by
    have a:=congrFun this i
    exact neg_eq_iff_eq_neg.mp a
  apply v
  funext j
  rw [G.row,G.row,force,←force G (π₀ j)]
  unfold LineGuard.pull
  rw [←Equiv.sum_comp π₀ (fun k=>G.B k*
    |sites G.u G.v k-sites G.u G.v (π₀ j)|⁻¹^3*(sites G.u G.v k-sites G.u G.v (π₀ j)))]
  apply sum_congr rfl
  intro k _
  have e:=Frame.rev_gap d j k
  unfold Frame.X at e
  rw [e,abs_neg]
  ring

def shift (G : Frame) := (G.u-2)/4

lemma reversed_side (d : G.v=G.u+2) (i : Label) :
    W (π₀ i)= 1-G.X i/2+2*shift G*Y 1 i + W i := by
  fin_cases i <;> norm_num [W,Y,EqualStep.shape,Frame.X,sites,EqualStep.flip,Fin.rev,shift,d] <;> ring

lemma reversed_rel (d : G.v=G.u+2) (i j : Label) (e : i≠j) :
    Beam.rel G.X W (π₀ i) (π₀ j)=
      1/2-2*shift G*Beam.rel G.X (Y 1) i j-Beam.rel G.X W i j := by
  have nz:= sub_ne_zero.mpr (G.distinct.ne e.symm)
  simp only [Beam.rel,reversed_side d,Frame.rev_gap d]
  field_simp
  ring

def net (G : Frame) (r s : ℕ) :=
  Strait.mean G.B G.X (fun i j=>Beam.rel G.X (Y 1) i j ^r*Beam.rel G.X W i j ^s)

lemma mass (d : G.v=G.u+2) (i j : Label) :
    Strait.pull G.B G.X (π₀ i) (π₀ j)=Strait.pull G.B G.X i j := by
  rw [Strait.pull,Strait.pull,reverse d,Frame.rev_gap d,abs_neg]
  ring

lemma raw (G : Frame) (r s : ℕ) :
    (LineFold.draft G false 1 1 0).raw r s=
      (LineFold.scene G false 1 G.B).project (net G r s) := by
  have m : LineFold.blend G 1 0=G.B := by funext j; simp [LineFold.blend]
  simp only [LineFold.draft,m,Diagram.start,LineFold.direct]
  rfl

lemma pure (d : G.v=G.u+2) (r : ℕ) (i : Label) :
    net G r 0 (π₀ i)=net G r 0 i := by
  unfold net Strait.mean
  rw [←Equiv.sum_comp π₀]
  apply sum_congr rfl
  intro j _
  simp only [mass d,Frame.rev_rel d,pow_zero]

lemma mixed (d : G.v=G.u+2) (r : ℕ) (i : Label) :
    net G r 1 (π₀ i)=net G r 0 i/2-2*shift G*net G (r+1) 0 i-net G r 1 i := by
  unfold net Strait.mean
  rw [←Equiv.sum_comp π₀]
  simp only [sum_div,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mass d,Frame.rev_rel d]
  by_cases h : i=j
  · subst j
    simp [Strait.pull]
  rw [reversed_rel d i j h]
  ring

lemma double (d : G.v=G.u+2) (i : Label) :
    let a := fun j=>net G 0 2 j-net G 0 1 j/2+2*shift G*net G 1 1 j
    a (π₀ i)=a i := by
  dsimp only
  unfold net Strait.mean
  simp only [sum_div,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  rw [←Equiv.sum_comp π₀]
  apply sum_congr rfl
  intro j _
  rw [mass d,Frame.rev_rel d]
  by_cases h : i=j
  · subst j
    simp [Strait.pull]
  rw [reversed_rel d i j h]
  ring

end Signed

end

end LineHinge
