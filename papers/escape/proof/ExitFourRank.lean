import ExitAlphabetFinal

/-! Four real tests and descent of their linear independence. -/
namespace Three.ExitFour
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitAlphabet ExitLift
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b : Edge → ℝ} {r : Edge → E}
  {k : ℝ →+* K} {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr}


def masks (l : Edge) (g h : ℝ) (e : Edge) := if e=l then g else h

def spans (l : Edge) (p : ι → Expr) : Prop :=
  ∀ c : ι → ℝ,
    (∀ g h : ℝ,g^2=1 → h^2=1 → (∑ u,c u*pulse (masks l g h) (p u))=0) →
    ∀ t,c t=0

def isolated (l : Edge) (a : Edge → ℝ) : Prop := ∀ e,e≠l → a l≠a e

def same (a b : Edge → ℝ) (r : Edge → E) : Prop :=
  ∀ e f,a e=a f → b e=b f → r e=r f

lemma masks_sq (l : Edge) {g h : ℝ} (d : g^2=1) (e : h^2=1) (u : Edge) :
    masks l g h u ^2=1 := by
  unfold masks
  split <;> assumption

lemma two (l : Edge) : ∃ e f,e≠l ∧ f≠l ∧ ∀ t : Edge,t=l ∨ t=e ∨ t=f := by
  cases l
  · exact ⟨.y,.z,by decide,by decide,by intro t;cases t <;> simp⟩
  · exact ⟨.x,.z,by decide,by decide,by intro t;cases t <;> simp⟩
  · exact ⟨.x,.y,by decide,by decide,by intro t;cases t <;> simp⟩

omit [CharZero K] in
lemma spans.extend (rank : spans l p) (k : ℝ →+* K) (c : ι → K)
    (w : ∀ g h : ℝ,g^2=1 → h^2=1 → (∑ u,c u*k (pulse (masks l g h) (p u)))=0) :
    ∀ t,c t=0 := by
  let _ : Algebra ℝ K := k.toAlgebra
  intro t
  by_contra n
  obtain ⟨f,d⟩:=Module.Projective.exists_dual_eq_one ℝ n
  have z : ∀ i,f (c i)=0 := by
    apply rank (fun i=>f (c i))
    intro g h u v
    have m (x : K) (y : ℝ) : f (x*k y)=f x*y := by
      rw [mul_comm,show k y*x=y • x from (Algebra.smul_def y x).symm,map_smul,
        smul_eq_mul,mul_comm]
    simpa only [map_sum,m,map_zero] using congrArg f (w g h u v)
  exact one_ne_zero (d.symm.trans (z t))

end
end Three.ExitFour
