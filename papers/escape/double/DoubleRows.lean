import DoubleProject

/-! Sum the character numerators with coefficients in the entire
constant field, not only the embedded reals. -/
namespace Three.DoubleRows
noncomputable section
open ExitTable ExitTrace ExitWave DoublePair DoubleProject DoubleClock
open RealPhase Outward.Example ExitPlane
variable {E K R ι : Type} [Field E] [Field K] [Field R] [Algebra R E]
  [Fintype ι] {i : K →+* E} {k : ℝ →+* K} {D : E → E} {s : E}
  {v : Point} {g : ℝ} {r : Bool → Edge → E} {d : Bool}

def lin (k : ℝ →+* K) (c : ι → K) (L : ι → Edge → ℝ) (e : Edge) :=
  ∑ j,c j*k (L j e)

def combine (k : ℝ →+* K) (c : ι → K) (X : ι → Test ℝ) : Test K :=
  ⟨lin k c (fun j => (X j).u),lin k c (fun j => (X j).x),
    fun e f => ∑ j,c j*k ((X j).Z e f)⟩

lemma collect (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E) (u : Edge → E)
    (c : ι → K) (X : ι → Test ℝ) (L : ι → Edge → ℝ) (e f : Edge) :
    (∑ j,i (c j)*DoublePair.term P k i s u (lift k (X j)) (k ∘ L j) e f) =
    DoublePair.term P k i s u (combine k c X) (lin k c L) e f := by
  simp only [DoublePair.term,combine,lin,lift,Function.comp_apply,Test.mix,num,
    ExitPolar.binary,map_sum,map_mul,map_div₀,Finset.sum_div,Finset.sum_mul,
    Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

structure Probes (ι : Type) [Fintype ι] (Z : Edge → ℝ) where
  X : ι → Test ℝ
  L : ι → Edge → ℝ
  B : ι → Edge → ℝ
  closed : ∀ j, tri (B j)=0
  entries : ∀ j e f, (X j).Z e f=ExitTiltTests.mix Z (B j) e f
  rank : ∀ {K : Type} [Field K] (k : ℝ →+* K) (c : ι → K),
    (∀ e, (∑ j,c j*k (L j e))=0) → (∀ e, (∑ j,c j*k (B j e))=0) → ∀ j,c j=0

variable {Z : Edge → ℝ}

lemma normal (A : Probes ι Z) (k : ℝ →+* K) (c : ι → K) :
    tri (lin k c A.B)=0 ∧ ∀ e f,(combine k c A.X).Z e f=
      DoubleSign.mixed k Z (lin k c A.B) e f := by
  constructor
  · simp only [tri,lin,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [←mul_add,←mul_add,←map_add,←map_add,show A.B j .x+A.B j .y+A.B j .z=0
      from A.closed j,map_zero,mul_zero]
  intro e f
  simp only [combine,A.entries,ExitTiltTests.mix,map_add,map_mul,DoubleSign.mixed,lin,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [CharZero E] [CharZero K] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem eliminate (p : ExitGauge.Frame R i D s) (h : Scalene v)
    (b : DoubleBands.Bounds v) (a : g≠0) (q : dates (i.comp k) s r (ExitSpinWeights.chart m v g))
    (zero : tri Z=0) (live : Z≠0) (A : Probes ι Z) (c : ι → K) (d : Bool)
    (u : ∀ e f, Ordered e f → made D
      (∑ j,i (c j)*DoublePair.term (ExitSpinWeights.chart m v g) k i
        (i (k (rate d))*s) (r d) (lift k (A.X j)) (k ∘ A.L j) e f)) :
    ∀ j,c j=0 := by
  have w := normal A k c
  have o := DoublePair.exclude (rescale p k d) h b a (q d)
    (combine k c A.X) (lin k c A.L) zero live w.1 w.2 (fun e f t => by
      rw [←collect]
      simpa only [map_inv₀] using
        p.restore (inv_ne_zero ((map_ne_zero k).mpr (pos d).ne')) (u e f t))
  exact A.rank k c (congrFun o.1) (congrFun o.2)

end
end Three.DoubleRows
