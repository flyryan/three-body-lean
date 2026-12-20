import PlaneReadImage

/-! A nonzero real polynomial on six readings vanishes on a small set. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


open MeasureTheory

theorem open_good (f : Test) : IsOpen {w : Coord | eval w f ≠ 0} := by
  have k : Continuous (fun w : Coord => eval w f) := by
    induction f using MvPolynomial.induction_on with
    | C t => simp only [eval_C]; exact continuous_const
    | add f g a b => simp only [map_add]; exact a.add b
    | mul_X f i a => simp only [map_mul,eval_X]; exact a.mul (continuous_apply i)
  exact isOpen_ne_fun k continuous_const

theorem dense_good {f : Test} (a : f ≠ 0) : Dense {w : Coord | eval w f ≠ 0} := by
  intro z
  apply mem_closure_iff_nhds.mpr
  intro S d
  by_contra v
  exact a (independent d (fun w g => by
    by_contra b
    exact v ⟨w,g,b⟩))


theorem univariate (a v : Coord) (f : Test) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = eval (a+t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C b => exact ⟨Polynomial.C b, fun t => by simp⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q,fun t => by rw [Polynomial.eval_add,hp,hq,map_add]⟩
  | mul_X f i h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨p * (Polynomial.C (a i)+Polynomial.X * Polynomial.C (v i)),fun t => by
      simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
        hp,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]⟩

theorem finite_roots {a : Coord} {f : Test} (h : eval a f ≠ 0) (v : Coord) :
    Set.Finite {t : ℝ | eval (a+t • v) f = 0} := by
  obtain ⟨p,d⟩ := univariate a v f
  have g : p ≠ 0 := by
    intro e
    apply h
    simpa only [e,Polynomial.eval_zero,zero_smul,add_zero] using (d 0).symm
  exact (Polynomial.finite_setOfPred_isRoot g).subset fun t j => (d t).trans j



theorem volume_good {f : Test} (h : f ≠ 0) (o : IsOpen {v : Coord | eval v f ≠ 0}) :
    ∀ᵐ v : Coord, eval v f ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a : Coord, eval a f ≠ 0 := by
    by_contra! r
    exact h (MvPolynomial.funext (fun x => (r x).trans (map_zero _).symm))
  let P := fun (v : Coord) (t : ℝ) => eval (a+t • v) f ≠ 0
  have e : MeasurableSet {x : Coord × ℝ | P x.1 x.2} :=
    (o.preimage (show Continuous (fun x : Coord × ℝ => a + x.2 • x.1) by fun_prop)).measurableSet
  have w : ∀ᵐ v : Coord, ∀ᵐ t : ℝ, P v t := by
    apply Eventually.of_forall
    intro v
    simpa only [P,ae_iff,not_ne_iff] using (finite_roots ha v).measure_zero volume
  obtain ⟨t,d,g⟩ := ((Measure.ae_ae_comm e).mp w |>.and (Measure.ae_ne volume 0)).exists
  have b := (Measure.quasiMeasurePreserving_smul (volume : Measure Coord) (inv_ne_zero g)).ae d
  have j := (measurePreserving_add_left (volume : Measure Coord) (-a)).quasiMeasurePreserving.ae b
  simpa only [P,smul_inv_smul₀ g,add_neg_cancel_left] using j

end
end Three.PlaneRead
