import ScaleFieldLine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Nullity by integrating along lines, then undoing a single affine rescaling. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MeasureTheory MvPolynomial

theorem nonzero {f : Three.Poly ℝ} (h : f ≠ 0) (o : IsOpen {v : Point | eval v f ≠ 0}) :
    ∀ᵐ v : Point, eval v f ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a : Point, eval a f ≠ 0 := by
    by_contra! r
    exact h (MvPolynomial.funext (fun x => (r x).trans (map_zero _).symm))
  let P := fun (v : Point) (t : ℝ) => eval (a+t • v) f ≠ 0
  have e : MeasurableSet {x : Point × ℝ | P x.1 x.2} :=
    (o.preimage (show Continuous (fun x : Point × ℝ => a + x.2 • x.1) by fun_prop)).measurableSet
  have w : ∀ᵐ v : Point, ∀ᵐ t : ℝ, P v t := by
    apply Eventually.of_forall
    intro v
    simpa only [P,ae_iff,not_ne_iff] using (finite_roots ha v).measure_zero volume
  obtain ⟨t,d,g⟩ := ((Measure.ae_ae_comm e).mp w |>.and (Measure.ae_ne volume 0)).exists
  have b := (Measure.quasiMeasurePreserving_smul (volume : Measure Point) (inv_ne_zero g)).ae d
  have j := (measurePreserving_add_left (volume : Measure Point) (-a)).quasiMeasurePreserving.ae b
  simpa only [P,smul_inv_smul₀ g,add_neg_cancel_left] using j

theorem almost {A : Point → Prop} (a : ImpulseSieve.Abundant A) :
    ∀ᵐ v : Point, A v := by
  obtain ⟨_,h,o,_,b⟩ := a
  exact (nonzero h o).mono b

end
end Three.ScaleField
