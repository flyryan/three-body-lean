import IncidenceAxis

/-! If a line were excluded, a nonzero equation in the first column alone would force all second-column translations. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


open MvPolynomial

def fold (a b : ℝ) : R →+* R :=
  eval₂Hom C (pack ((C a:R) • Xd) ((C b:R) • Xd))

lemma evaluated (a b : ℝ) (x y : V ℝ) (f : R) :
    eval (pack x y) (fold a b f)=eval (pack (a • x) (b • x)) f := by
  have w : (eval (pack x y)).comp (fold a b)=eval (pack (a • x) (b • x)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,fold,eval₂Hom_C,eval_C,eval_C]
    intro i
    rw [RingHom.comp_apply,fold,eval₂Hom_X',eval_X]
    rcases i with i|i
    · change eval (pack x y) (C a*X (.inl i))=a*x i
      rw [map_mul,eval_C,eval_X];rfl
    change eval (pack x y) (C b*X (.inl i))=b*x i
    rw [map_mul,eval_C,eval_X];rfl
  exact DFunLike.congr_fun w _

lemma fixed_multiple (z : V ℝ) (a : ℝ) (i : Fin 3) : delta z (C a*Xd i)=0 := by
  rw [prodD (rule z),fixed,left,zero_mul,mul_zero,add_zero]

set_option maxHeartbeats 700000 in
lemma folded (a b : ℝ) (z : V ℝ) (f : R) : delta z (fold a b f)=0 := by
  induction f using MvPolynomial.induction_on with
  | C t => rw [fold,eval₂Hom_C,fixed]
  | add f g i j => rw [map_add,(rule z).add,i,j,add_zero]
  | mul_X f i j =>
    have k : delta z (fold a b (X i))=0 := by
      rw [fold,eval₂Hom_X']
      rcases i with i|i
      · exact fixed_multiple z a i
      exact fixed_multiple z b i
    rw [map_mul,prodD (rule z),j,k,zero_mul,mul_zero,add_zero]

end
end Three.Incidence
