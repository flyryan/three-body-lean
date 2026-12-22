import DoubleSingle

/-! Eliminate all coefficients of a primitive relation over a finite
Galois extension of the shared clock. -/
namespace Three.DoubleFinite
noncomputable section
open ExitLift ExitTrace ExitAlphabet ExitWave DoubleProject DoubleClock DoubleRows
open RealPhase Outward.Example ExitPlane
variable {E K R ι : Type} [Field E] [Field K] [Field R] [Algebra R E]
  [Fintype ι] {i : K →+* E} {k : ℝ →+* K} {D : E → E} {s : E}
  {r : Bool → Edge → E} {d : Bool} {e f : Edge} {v : Point} {Z : Edge → ℝ}

abbrev Index (ι : Type) := ι ⊕ Bool × ι
abbrev diagram (v : Point) := ExitSpinWeights.chart m v 1
abbrev columns (v : Point) := ExitKernel.table m v (offset m v 1) 1

structure Panel (ι : Type) [Fintype ι] (v : Point) (Z : Edge → ℝ) where
  probes : Probes ι Z
  M : Bool → ι → Observe
  rank : ∀ {K : Type} [Field K] (k : ℝ →+* K) (c : ι → K),
    (∀ d e, (∑ j,c j*k (M d j ((columns v).a e)))=0) → ∀ j,c j=0

variable (A : Panel ι v Z)

def low (d : Bool) (j : ι) := ExitWave.first (columns v) (A.M d j)
def high (j : ι) := DoubleRead.read (diagram v) (A.probes.X j) (A.probes.L j)

def atDate (k : ℝ →+* E) (s : E) (r : Bool → Edge → E) (v : Point) (d : Bool) :=
  run k (k (rate d)*s) (r d) (diagram v).pos

def value (k : ℝ →+* E) (s : E) (r : Bool → Edge → E) : Index ι → E
  | .inl j => ∑ d,k (rate d)*atDate k s r v d (low A d j)
  | .inr (d,j) => k (rate d)*atDate k s r v d (high A j)

def part (i : K →+* E) (k : ℝ →+* K) (s : E) (r : Bool → Edge → E)
    (v : Point) (d : Bool) (c : ι → K) (X : ι → Expr) :=
  ∑ j,i (c j)*atDate (i.comp k) s r v d (X j)

def block (i : K →+* E) (k : ℝ →+* K) (s : E) (r : Bool → Edge → E)
    (c : Index ι → K) (d : Bool) :=
  part i k s r v d (fun j => c (.inl j)) (low A d) +
    part i k s r v d (fun j => c (.inr (d,j))) (high A)

lemma total (i : K →+* E) (k : ℝ →+* K) (s : E) (r : Bool → Edge → E)
    (c : Index ι → K) (d : Bool) :
    (∑ j,i (c j)*value A (i.comp k) s r j) =
    i (k (rate d))*block A i k s r c d + i (k (rate (!d)))*block A i k s r c (!d) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [value,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=ι)) (t:=Finset.univ (α:=Bool))]
  have pair (F : Bool → E) : ∑ j,F j = F d+F (!d) := by
    cases d <;> simp [add_comm]
  rw [pair,pair]
  simp only [block,part,mul_add,Finset.mul_sum,RingHom.comp_apply,mul_left_comm (i (k _))]
  abel

lemma shifted (p : ExitGauge.Frame R i D s) (a : Switch R r d e)
    (k : ℝ →+* K) (c : ι → K) (X : ι → Expr) (v : Point) :
    diff a.σ (part i k s r v (!d) c X)=0 := by
  simp only [part,atDate,map_sum,scale p,RingHom.comp_apply,away p a,mul_zero,Finset.sum_const_zero]

variable [CharZero E] [CharZero K] [FiniteDimensional R E] {c : Index ι → K}

omit [CharZero K] in
lemma isolate (p : ExitGauge.Frame R i D s) (a : Switch R r d e)
    (u : made D (∑ j,i (c j)*value A (i.comp k) s r j)) :
    made D (diff a.σ (block A i k s r c d)) := by
  rw [total A i k s r c d] at u
  have z := exact_diff p a.σ u
  have y : diff a.σ (block A i k s r c (!d))=0 := by
    rw [block,map_add,shifted p a,shifted p a,add_zero]
  rw [map_add,scale p,scale p,y,mul_zero,add_zero] at z
  exact z.cancel p.law (p.fix _) ((map_ne_zero i).mpr ((map_ne_zero k).mpr (pos d).ne'))

omit [CharZero K] in
lemma mixed (p : ExitGauge.Frame R i D s) (q : dates (i.comp k) s r (diagram v))
    (a : Switch R r d e) (b : Switch R r d f) (o : DoublePair.Ordered e f)
    (u : made D (∑ j,i (c j)*value A (i.comp k) s r j)) :
    made D (∑ j,i (c (.inr (d,j)))*DoublePair.term (diagram v) k i
      (i (k (rate d))*s) (r d) (lift k (A.probes.X j)) (k ∘ A.probes.L j) e f) := by
  have t := exact_diff p b.σ (isolate A p a u)
  have Q : Roots (i.comp k) (i (k (rate d))*s) (r d) (diagram v).pos (diagram v).heights := q d
  simp only [block,part,atDate,map_add,map_sum,scale p,RingHom.comp_apply,here p a b,
    low,first_zero _ _ _ _ _ _ o,mul_zero,Finset.sum_const_zero,zero_add,high,
    DoubleProject.project Q _ _ o,mul_left_comm _ (4:E),←Finset.mul_sum] at t
  exact t.cancel p.law (by simpa only [map_ofNat] using p.fix 4) (by norm_num)

theorem finite [IsGalois R E] [IsAlgClosed K]
    (p : ExitGauge.Frame R i D s) (h : Scalene v) (b : DoubleBands.Bounds v)
    (zero : tri Z=0) (live : Z≠0) (q : dates (i.comp k) s r (diagram v))
    (u : made D (∑ j,i (c j)*value A (i.comp k) s r j)) : ∀ j,c j=0 := by
  have H (d : Bool) : ∀ j,c (.inr (d,j))=0 := by
    refine eliminate p h b one_ne_zero q zero live A.probes (fun j => c (.inr (d,j))) d ?_
    intro e f o
    exact mixed A p q (switches p h b q d e).some (switches p h b q d f).some o u
  have L : ∀ j,c (.inl j)=0 := by
    refine A.rank k (fun j => c (.inl j)) ?_
    intro d e
    obtain ⟨a⟩ := switches p h b q d e
    have t := isolate A p a u
    simp only [block,part,H,map_zero,zero_mul,Finset.sum_const_zero,add_zero] at t
    exact DoubleSingle.detect p q a (columns v) (A.M d) (fun j => c (.inl j)) t
  rintro (j|⟨d,j⟩)
  · exact L j
  exact H d j

end
end Three.DoubleFinite
