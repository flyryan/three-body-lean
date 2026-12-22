import SampleRootExtension

/-! Include total inversion at zero. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ ν : Type} {f g : Signal ι}


lemma inverse_graph (x y : ℝ) :
    (∃ _w : ℝ, (x*y-1)^2*(x^2+y^2)=0) ↔ y=x⁻¹ := by
  simp only [exists_const,mul_eq_zero,sq_eq_zero_iff,sqs,sub_eq_zero]
  by_cases e : x=0
  · simp [e]
  simp only [e,false_and,or_false]
  constructor
  · intro h
    apply mul_left_cancel₀ e
    rw [h,mul_inv_cancel₀ e]
  rintro rfl
  exact mul_inv_cancel₀ e

theorem Term.inv (a : Term f) : Term (fun s t x => (f s t x)⁻¹) := by
  refine adjoin a (·⁻¹) (fun x y _ => (x*y-1)^2*(x^2+y^2))
    (fun _ x y _ => (x*y-1)^2*(x^2+y^2)) ?_ inverse_graph
  intros
  simp only [map_mul,map_pow,map_sub,map_add,map_one]

theorem Term.div (a : Term f) (b : Term g) : Term (fun s t x => f s t x / g s t x) := by
  simpa only [div_eq_mul_inv] using a.mul b.inv

end
end Three.SampleTerm
