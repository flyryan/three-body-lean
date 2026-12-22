import DoubleFinite

/-! Place both triples of roots and the putative primitive in one
finite normal extension. Transport the two readings together. -/
namespace Three.DoubleAdjoin
noncomputable section
open ZPlane LineChart LinePolynomial LineAdjoin ExitLift ExitAlphabet ExitWave
open DoubleClock DoubleFinite ExitPlane
open RealPhase (Point)
variable {E K L ι : Type} [Field E] [Field K] [Field L] [Fintype ι]
  {i : K →+* E} {k : ℝ →+* K} {D : E → E} {s x : E} {j : FieldOf K →+* E}
  {r : Bool → Edge → E} {v : Point} {Z : Edge → ℝ}

lemma pass (A : Panel ι v Z) (u : E →+* L) (k : ℝ →+* E) (s : E)
    (r : Bool → Edge → E) (l : Index ι) :
    u (value A k s r l)=value A (u.comp k) (u s) (fun d => u ∘ r d) l := by
  rcases l with l|⟨d,l⟩ <;>
    simp only [value,atDate,map_sum,map_mul,ExitAlphabet.transport,RingHom.comp_apply]

lemma radical (a : Param i s j) (q : dates (i.comp k) s r (diagram v)) (d : Bool)
    (e : Edge) : IsAlgebraic j.fieldRange (r d e) := by
  apply IsAlgebraic.of_pow (show 0<2 by decide)
  rw [(q d).square]
  have h (c) : i (k c)∈j.fieldRange := ⟨_,a.base _⟩
  have p := j.fieldRange.mul_mem (h (rate d)) (show s∈j.fieldRange from ⟨_,a.var⟩)
  let y : j.fieldRange := ⟨_,j.fieldRange.add_mem
    (j.fieldRange.pow_mem (j.fieldRange.add_mem p (h ((diagram v).pos e))) 2)
    (h ((diagram v).heights e))⟩
  exact (isIntegral_algebraMap (A:=E) (R:=j.fieldRange) (x:=y)).isAlgebraic

lemma down (a : Param i s j) (q : dates (i.comp k) s r (diagram v))
    (S : IntermediateField j.fieldRange E) (z : ∀ d e,r d e ∈ S) :
    dates (((localMap S).comp (scalar K)).comp k) (localMap S (coordinate K))
      (fun d e => (⟨r d e,z d e⟩ : S)) (diagram v) := by
  intro d
  refine ⟨fun e => (map_ne_zero (embedding S)).mp ((q d).live e),?_,(q d).height⟩
  intro e
  apply (embedding S).injective
  simp only [ExitPulse.normSq,map_add,map_mul,map_pow,RingHom.comp_apply,
    coordinate_eq S a,constant_eq S a]
  exact (q d).square e

variable [CharZero E] [CharZero K] [IsAlgClosed E]

omit [CharZero K] in
lemma collect (a : Param i s j) (q : dates (i.comp k) s r (diagram v))
    (alg : AlgebraicOver j.fieldRange.subtype x) :
    ∃ S : IntermediateField j.fieldRange E,FiniteDimensional j.fieldRange S ∧
      IsGalois j.fieldRange S ∧ x∈S ∧ ∀ d e,r d e∈S := by
  obtain ⟨f,h,z⟩ := alg
  have ax : IsAlgebraic j.fieldRange x := ⟨f,h,by rw [Polynomial.aeval_def];exact z⟩
  have w := radical a q
  obtain ⟨S,h₁,g₁,a₁,a₂,a₃,hx⟩ := ExitForce.collect
    (w false .x) (w false .y) (w false .z) ax
  obtain ⟨T,h₂,g₂,b₁,b₂,b₃,_⟩ := ExitForce.collect
    (w true .x) (w true .y) (w true .z) ax
  have u : S ≤ S ⊔ T := le_sup_left
  have t : T ≤ S ⊔ T := le_sup_right
  let _ := IntermediateField.finiteDimensional_sup S T
  let _ := IntermediateField.normal_sup j.fieldRange E S T
  refine ⟨S⊔T,inferInstance,IsGalois.mk,u hx,?_⟩
  intro d e
  cases d
  · apply u;cases e <;> assumption
  apply t;cases e <;> assumption

theorem algebraic [IsAlgClosed K] (A : Panel ι v Z)
    (h : Scalene v) (b : DoubleBands.Bounds v) (zero : tri Z=0) (live : Z≠0)
    (a : Param i s j) (l : Law D) (t : D s=1) (f : ∀ c,D (i c)=0)
    (q : dates (i.comp k) s r (diagram v)) (c : Index ι → K)
    (eq : D x=∑ e,i (c e)*value A (i.comp k) s r e)
    (alg : AlgebraicOver j.fieldRange.subtype x) : ∀ e,c e=0 := by
  obtain ⟨S,dim,gal,hx,z⟩ := collect a q alg
  obtain ⟨U,o₁,d₁,f₁,H⟩ := LineAdjoin.restrict S a l t f
  have p : ExitGauge.Frame j.fieldRange ((localMap S).comp (scalar K)) U
      (localMap S (coordinate K)) := ⟨o₁,d₁,f₁,_,LineAdjoin.parameter S,base S⟩
  apply DoubleFinite.finite A p h b zero live (down a q S z)
  refine ⟨⟨x,hx⟩,?_⟩
  apply (embedding S).injective
  have m : (embedding S).comp (((localMap S).comp (scalar K)).comp k)=i.comp k :=
    RingHom.ext (fun _ => constant_eq S a _)
  rw [←H]
  simp only [map_sum,map_mul,pass,m,coordinate_eq S a,RingHom.comp_apply,constant_eq S a]
  exact eq

end
end Three.DoubleAdjoin
