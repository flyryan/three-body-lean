module

public import LinePivot.Reverse
public import LineGuard.Place

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset Strait Tilt Horizon LinePencil Set Filter Beam EqualStep

namespace Frame
variable {F : Frame} {μ : List4 ℝ}
  {I : Set ℝ} {Q V₀ : ℝ → Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {σ α β γ ν p δ t : ℝ}


variable {A : ValuationSubring ℝ}

/-- A pole in a valued field has reciprocal in the maximal ideal. -/
lemma pole_zero {r : ℝ} (h : r∉A) : Over A r⁻¹ 0 := by
  obtain ⟨w,hw⟩:=Over.iff.mpr ((A.mem_or_inv_mem r).resolve_left h)
  by_cases c : w=0
  · simpa only [c] using hw
  apply False.elim
  apply h
  exact Over.iff.mp ⟨w⁻¹,by simpa only [inv_inv] using hw.inv c⟩

lemma turned_pole (h : t/δ∉A) (u : Over A F.u 4) (z : (2 : FieldAt A)≠0) :
    Over A (partner F.u δ t/turned F.u δ t) 2 := by
  have nz : t≠0 := fun e=>h (by rw [e,zero_div];exact A.zero_mem)
  have w : Over A (δ/t) 0 := by simpa only [inv_div] using pole_zero h
  have l : Over A 2 2 := by simpa only [Nat.cast_ofNat] using Over.nat (A:=A) 2
  have k : (4:FieldAt A)-2-4*0≠0 := by convert z using 1; ring
  have r:= (u.sub ((u.add l).mul w)).div ((u.sub l).sub (u.mul w)) k
  apply r.congr
  · unfold partner turned
    rw [show F.u-(F.u+2)*(δ/t)=(F.u*t-(F.u+2)*δ)/t by field_simp,
        show F.u-2-F.u*(δ/t)=((F.u-2)*t-F.u*δ)/t by field_simp,
        div_div_div_cancel_right₀ nz,div_div_div_cancel_right₀ (show (2:ℝ)≠0 by norm_num)]
  · apply (div_eq_iff k).mpr
    ring

/-- If the outer gaps agree, either direction or its reversal is integral.
This keeps the physical restrictions on both masses and velocities. -/
theorem pivot_regular (regular : F.Regular) (d : F.v=F.u+2)
    (u : Over A F.u 4) (z₂ : (2 : FieldAt A)≠0)
    (n : ¬LineCensus.PairedOrder μ) (h : Central μ I Q V₀ U B ν)
    (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (a : Oblique U B x y z σ α β γ F.u F.v)
    (hβ : 4*β^2=1) (e : ∀ i,axis B 0 y i=p*sites F.u F.v i+shape δ t i) :
    ∃ r : ℝ, r∈A ∧ F.Pivot r := by
  obtain ⟨g,j⟩:=pivot_both regular d n h flat a hβ e
  by_cases b : t/δ∈A
  · exact ⟨_,b,g⟩
  exact ⟨_,Over.iff.mp ⟨_,turned_pole b u z₂⟩,j⟩

end Frame

end

end LineChart
