import DoubleAdjoin

/-! Algebraic independence over the shared time, for arbitrary differential
fields. The finite descent uses the full field of differential constants. -/
namespace Three.DoubleFree
noncomputable section
open ZPlane ExitRate ExitLift ExitAlphabet ExitWave DoubleClock DoubleFinite
open RealPhase (Point)
open ExitPlane
variable {E ι : Type} [Field E] [CharZero E] [Fintype ι]
  {k : ℝ →+* E} {D : E → E} {s x : E}
  {r : Bool → Edge → E} {v : Point} {Z : Edge → ℝ}

lemma closed [IsAlgClosed E] (A : Panel ι v Z) (h : Scalene v) (b : DoubleBands.Bounds v)
    (zero : tri Z=0) (live : Z≠0) (clock : Clock k D s) (q : dates k s r (diagram v))
    (c : Index ι → E) (mc : ∀ j,D (c j)=0) (eq : D x=∑ j,c j*value A k s r j)
    (fix : rigid D s x) : ∀ j,c j=0 := by
  let K := LineFlex.constants clock.law
  have : IsAlgClosed K := LineGaps.closed clock.law
  let j : ℝ →+* K := k.codRestrict K clock.real
  let y : Index ι → K := fun e => ⟨c e,mc e⟩
  obtain ⟨i,m⟩ := LinePlaces.variable_map (i:=K.subtype) clock.law clock.step (fun a => a.property)
  have alg : AlgebraicOver i.fieldRange.subtype x := by
    by_contra n
    obtain ⟨W,l,f,u⟩ := LineKinetic.vary n
    have g (e : K) : W (K.subtype e)=0 := f ⟨_,⟨_,m.base e⟩⟩
    exact one_ne_zero (u.symm.trans (fix W ⟨l,fun w a => g ⟨w,a⟩,f ⟨_,⟨_,m.var⟩⟩⟩))
  intro e
  have z := DoubleAdjoin.algebraic (k:=j) A h b zero live m clock.law clock.step
    (fun a => a.property) q y eq alg e
  exact (congrArg K.subtype z).trans (map_zero _)

lemma detect (A : Panel ι v Z) (h : Scalene v) (b : DoubleBands.Bounds v)
    (zero : tri Z=0) (live : Z≠0) (clock : Clock k D s) (q : dates k s r (diagram v))
    (c : Index ι → E) (mc : ∀ j,D (c j)=0) (eq : D x=∑ j,c j*value A k s r j)
    (fix : rigid D s x) : ∀ j,c j=0 := by
  let i := algebraMap E (AlgebraicClosure E)
  obtain ⟨T,m,w⟩ := extend_rule i.injective (clock.law.post i)
  have d : ∀ z,T (i z)=i (D z) := w
  have ck : Clock (i.comp k) T (i s) :=
    ⟨m,by rw [d,clock.step,map_one],by intro a;rw [RingHom.comp_apply,d,clock.real,map_zero]⟩
  have Q : dates (i.comp k) (i s) (fun u => i ∘ r u) (diagram v) := by
    intro u
    refine ⟨fun e => (map_ne_zero i).mpr ((q u).live e),?_,(q u).height⟩
    intro e
    simpa only [ExitPulse.normSq,map_pow,map_add,map_mul,RingHom.comp_apply,Function.comp_apply]
      using congrArg i ((q u).square e)
  have z : T (i x)=∑ e,(i ∘ c) e*value A (i.comp k) (i s) (fun u => i ∘ r u) e := by
    rw [d,eq]
    simp only [map_sum,map_mul,DoubleAdjoin.pass,Function.comp_apply]
  intro e
  apply (map_eq_zero_iff _ i.injective).mp
  exact closed A h b zero live ck Q (i ∘ c)
    (fun j => by rw [Function.comp_apply,d,mc,map_zero]) z (ExitDetect.fixed i d fix) e

lemma date_fixed (clock : Clock k D s) (q : dates k s r (diagram v)) (d : Bool) (X : Expr) :
    rigid D s (k (rate d)*atDate k s r v d X) := by
  have n := (map_ne_zero k).mpr (pos d).ne'
  have u := constants s (clock.real (rate d))
  apply u.mul
  let T := LineValue.logD D (k (rate d))⁻¹
  have a : Clock k T (k (rate d)*s) := by
    refine ⟨LineValue.logD_law clock.law _,?_,?_⟩
    · unfold T
      rw [LineValue.logD,prodD clock.law,clock.real,clock.step]
      simp [n]
    intro x
    simp only [T,LineValue.logD,clock.real,mul_zero]
  intro W m
  apply run_fixed a (q d) X W
  refine ⟨m.1,fun x t => m.2.1 x ?_,(u.mul (ExitRate.time D s)) W m⟩
  exact (mul_eq_zero.mp t).resolve_left (inv_ne_zero n)

theorem injective (A : Panel ι v Z) (h : Scalene v) (b : DoubleBands.Bounds v)
    (zero : tri Z=0) (live : Z≠0) (clock : Clock k D s) (q : dates k s r (diagram v))
    {z : Index ι → E} (f : ∀ j,D (z j)=value A k s r j) :
    Function.Injective (ExitPrimitive.read k s z) := by
  apply ExitPrimitive.injective clock
  · intro j
    rw [f]
    rcases j with j|⟨d,j⟩
    · rw [value,Fintype.sum_bool]
      exact (date_fixed clock q _ _).add (date_fixed clock q _ _)
    exact date_fixed clock q d _
  intro c mc y
  refine detect A h b zero live clock q c mc ?_ y
  rw [ExitRows.total clock.law]
  simp only [prodD clock.law,mc,zero_mul,zero_add,f]

end
end Three.DoubleFree
