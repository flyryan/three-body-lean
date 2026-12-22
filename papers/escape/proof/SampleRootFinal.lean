import SampleRootInverse

/-! Specify the nonnegative real square root, including the convention on negative inputs. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ ν : Type} {f g : Signal ι}


lemma sqrt_graph (x y : ℝ) :
    (∃ w : ℝ, ((y^2-x)^2+(y-w^2)^2)*(y^2+(x+w^2)^2)=0) ↔ y=Real.sqrt x := by
  constructor
  · rintro ⟨w,e⟩
    rw [mul_eq_zero,sqs,sqs] at e
    rcases e with ⟨l,k⟩|⟨l,k⟩
    · rw [←sub_eq_zero.mp l,Real.sqrt_sq (show 0 ≤ y by nlinarith)]
    rw [l,Real.sqrt_eq_zero_of_nonpos (show x ≤ 0 by nlinarith)]
  rintro rfl
  rcases le_total 0 x with e|e
  · refine ⟨Real.sqrt (Real.sqrt x),?_⟩
    rw [Real.sq_sqrt e,Real.sq_sqrt (Real.sqrt_nonneg _)]
    ring
  refine ⟨Real.sqrt (-x),?_⟩
  rw [Real.sq_sqrt (neg_nonneg.mpr e),Real.sqrt_eq_zero_of_nonpos e]
  ring

theorem Term.sqrt (a : Term f) : Term (fun s t x => Real.sqrt (f s t x)) := by
  refine adjoin a Real.sqrt (fun x y w => ((y^2-x)^2+(y-w^2)^2)*(y^2+(x+w^2)^2))
    (fun _ x y w => ((y^2-x)^2+(y-w^2)^2)*(y^2+(x+w^2)^2)) ?_ sqrt_graph
  intros
  simp only [map_mul,map_pow,map_sub,map_add]

theorem Term.abs (a : Term f) : Term (fun s t x => |f s t x|) := by
  simpa only [Real.sqrt_sq_eq_abs] using (a.pow 2).sqrt

end
end Three.SampleTerm
