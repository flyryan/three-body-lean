module

public import LinePivot.Orders

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset LineJet

/-! At equal outer gaps, solve the central equations with the center
placed at the midpoint. Reversal fixes that solution even for signed
masses. Every pure moment of the direction t=1 is odd under reversal. -/

namespace Frame

variable {F : Frame}
local notation "π₀" => EqualStep.flip

lemma rev_sites (d : F.v=F.u+2) (i : Label) : F.X (π₀ i)=F.v-F.X i := by
  fin_cases i <;> norm_num [X,sites,d,EqualStep.flip,Fin.rev]

lemma rev_shape (i : Label) : Y 1 (π₀ i)=1-Y 1 i := by
  fin_cases i <;> norm_num [Y,EqualStep.shape,EqualStep.flip,Fin.rev]

lemma rev_gap (d : F.v=F.u+2) (i j : Label) :
    F.X (π₀ j)-F.X (π₀ i) = -(F.X j-F.X i) := by
  rw [rev_sites d,rev_sites d]
  ring

lemma rev_rel (d : F.v=F.u+2) (i j : Label) :
    Beam.rel F.X (Y 1) (π₀ i) (π₀ j)=Beam.rel F.X (Y 1) i j := by
  rw [Beam.rel,Beam.rel,rev_shape,rev_shape,rev_gap d,
    show 1-Y 1 j-(1-Y 1 i)= -(Y 1 j-Y 1 i) by ring,neg_div_neg_eq]

lemma rev_moment (d : F.v=F.u+2) {m : List4 ℝ} (s : ∀ i,m (π₀ i)=m i) (n : ℕ)
    (i : Label) : Strait.moment m F.X (Y 1) n (π₀ i) = -Strait.moment m F.X (Y 1) n i := by
  unfold Strait.moment Strait.mean
  rw [←Equiv.sum_comp π₀,←sum_neg_distrib]
  refine sum_congr rfl (fun j _=>?_ )
  dsimp only
  rw [rev_rel d,Strait.pull,Strait.pull,s,rev_gap d,abs_neg]
  ring

lemma rev_out (d : F.v=F.u+2) {m : List4 ℝ} (s : ∀ i,m (π₀ i)=m i) (n : ℕ) :
    F.out 1 (Strait.moment m F.X (Y 1) n)=0 := by
  have e : Strait.moment m F.X (Y 1) n 3= -Strait.moment m F.X (Y 1) n 0 :=
    rev_moment d s n 0
  have p : Strait.moment m F.X (Y 1) n 2= -Strait.moment m F.X (Y 1) n 1 :=
    rev_moment d s n 1
  unfold out high low Axes.rest Axes.lead
  rw [e,p]
  have f : F.v-F.u=2:=by linarith
  linear_combination -(Strait.moment m F.X (Y 1) n 1-Strait.moment m F.X (Y 1) n 0)/2*f

def middle (F : Frame) : List4 ℝ := fun i=>F.v/2*F.B i+1*F.C i

lemma middle_force (F : Frame) (i : Label) :
    pull F.u F.v F.middle i=F.v/2-F.X i := by
  unfold middle
  rw [←F.row,skew_linear]
  unfold B C
  rw [right _ F.pf,right _ F.pf]
  ring

lemma middle_symm (d : F.v=F.u+2) : ∀ i, F.middle (π₀ i)= F.middle i := by
  have v : Function.Injective (skew F.gaps) :=
    Function.LeftInverse.injective (f:=skew F.gaps) (g:=solve F.gaps) (left F.gaps F.pf)
  suffices F.middle ∘ π₀ = F.middle from fun i => congrFun this i
  apply v
  rw [F.row,F.row]
  funext i
  calc
    _ = -pull F.u F.v F.middle (π₀ i) := by
      unfold pull
      rw [←Equiv.sum_comp π₀ (fun j=>F.middle j*
        |sites F.u F.v j-sites F.u F.v (π₀ i)|⁻¹^3*(sites F.u F.v j-sites F.u F.v (π₀ i))),
        ←sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      have e:=rev_gap d i j
      unfold X at e
      rw [e,abs_neg,Function.comp_apply]
      ring
    _ = _ := by rw [middle_force,middle_force,rev_sites d];ring

lemma paired (d : F.v=F.u+2) : F.Paired := by
  have g : F.firstTest F.middle 1=0 := rev_out d (middle_symm d) 1
  unfold middle at g
  rw [first_linear] at g
  have a : F.H 1=F.L 1*(F.v/2) := by unfold H L; linear_combination -g
  have h : ∀ i,F.N 1 i = F.L 1*F.middle i := by
    intro i
    rw [N,a,middle]
    ring
  have e : ∀ i,F.N 1 (π₀ i)=F.N 1 i := by
    intro i
    rw [h,h,middle_symm d i]
  intro n _
  rw [edgeOut,F.raw_zero]
  exact rev_out d e n

end Frame

end

end LineChart
