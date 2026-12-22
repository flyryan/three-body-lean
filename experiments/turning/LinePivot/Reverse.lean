module

public import LinePivot.Physical
public import Oar.Select
public import EqualStep.Mirror

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset Strait Tilt Horizon LinePencil Set Filter Beam EqualStep

namespace Frame
variable {F : Frame} {μ : List4 ℝ}
  {I : Set ℝ} {Q V₀ : ℝ → Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {σ α β γ ν p δ t : ℝ}


/-- A reversal changes the sign of the longitudinal unit. The intercept
has to be based at the new first label. -/
lemma reversed_axis (i : Label) :
    axis (B ∘ EqualStep.flip) 0 y i=axis B 0 y (EqualStep.flip i)-axis B 0 y 3 := by
  change (B (EqualStep.flip i)-B 3) ⬝ᵥ y=_
  simp only [axis,sub_dotProduct]
  ring

lemma mirror_sites (d : F.v=F.u+2) (i : Label) :
    sites F.u F.v (EqualStep.flip i)=F.v-sites F.u F.v i := by
  fin_cases i <;> norm_num [sites,EqualStep.flip,Fin.revPerm,Fin.rev,d]

lemma reverse_oblique (d : F.v=F.u+2) (a : Oblique U B x y z σ α β γ F.u F.v) :
    Oblique (U ∘ EqualStep.flip) (B ∘ EqualStep.flip) x y z (-σ) α β γ F.u F.v := by
  refine ⟨⟨fun i j=>a.line (EqualStep.flip i) (EqualStep.flip j),
    a.orthogonal,a.positive,?_,?_⟩,⟨neg_ne_zero.mpr a.ne,a.unit,?_⟩,a.sign,?_⟩
  · funext i
    rw [reversed_axis,a.along,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,reversed_axis]
    simp only [smul_eq_mul,mul_sub]
  · intro i j
    simp only [reversed_axis,sub_sub_sub_cancel_right]
    exact a.shear _ _
  · intro i j
    simp only [Function.comp_apply,a.step,mirror_sites d]
    congr 1
    ring
  · rintro ⟨k,e⟩
    apply a.depth
    refine ⟨-k,fun i=>?_⟩
    have u (j : Label) : EqualStep.flip (EqualStep.flip j)=j := by fin_cases j <;> decide
    have w (j : Label) := e (EqualStep.flip j)
    have v (j : Label) : axis B 0 y j-axis B 0 y 3=k*(F.v-sites F.u F.v j) := by
      simpa only [reversed_axis,u,mirror_sites d] using w j
    have z₀ := v 0
    rw [show axis B 0 y 0=0 by simp [axis],show sites F.u F.v 0=0 from rfl] at z₀
    linear_combination v i - z₀

lemma reverse_central (h : Central μ I Q V₀ U B ν) :
    Central (μ ∘ EqualStep.flip) I (fun s=>Q s ∘ EqualStep.flip)
      (fun s=>V₀ s ∘ EqualStep.flip) (U ∘ EqualStep.flip) (B ∘ EqualStep.flip) ν := by
  refine ⟨Oar.transfer EqualStep.flip h.toSeparate,h.pos,?_,?_⟩
  · intro i j
    rw [Oar.reorder]
    exact h.inward _ _
  · intro i j
    rw [Oar.reorder]
    exact h.intercept _ _

def turned (u δ t : ℝ) := ((u-2)*t-u*δ)/2
def partner (u δ t : ℝ) := (u*t-(u+2)*δ)/2

lemma reverse_shape (d : F.v=F.u+2)
    (e : ∀ i,axis B 0 y i=p*sites F.u F.v i+shape δ t i) (i : Label) :
    axis (B ∘ EqualStep.flip) 0 y i=
    (-p+(δ-t)/2)*sites F.u F.v i+shape (turned F.u δ t) (partner F.u δ t) i := by
  rw [reversed_axis,e,e]
  fin_cases i <;>
    norm_num [sites,shape,EqualStep.flip,Fin.revPerm,Fin.rev,d,turned,partner] <;> ring

lemma paired_after (h : ¬LineCensus.PairedOrder μ) :
    ¬LineCensus.PairedOrder (μ ∘ EqualStep.flip) := by
  intro p
  exact h ⟨p.1.symm,p.2.symm⟩

/-- Both directions describe the same physical solution. No denominator
in the reversed shape reduces the set of admissible physical states. -/
theorem pivot_both (regular : F.Regular) (d : F.v=F.u+2)
    (n : ¬LineCensus.PairedOrder μ) (h : Central μ I Q V₀ U B ν)
    (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (a : Oblique U B x y z σ α β γ F.u F.v)
    (hβ : 4*β^2=1) (e : ∀ i,axis B 0 y i=p*sites F.u F.v i+shape δ t i) :
    F.Pivot (t/δ) ∧ F.Pivot (partner F.u δ t / turned F.u δ t) := by
  have dist : 2≤F.v-F.u := by linarith
  refine ⟨pivot_physical regular dist n h flat a hβ e,
    pivot_physical regular dist (paired_after n) (reverse_central h) ?_
      (reverse_oblique d a) hβ (reverse_shape d e)⟩
  filter_upwards [flat] with s hs
  obtain ⟨v,hv,r⟩:=hs
  exact ⟨v,hv,fun i j=>r (EqualStep.flip i) (EqualStep.flip j)⟩

end Frame

end

end LineChart
