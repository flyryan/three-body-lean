import StretchPolynomial

/-! If D²q=Dq, the moving part of every coordinate is a fixed multiple of a single transcendental. Every real polynomial identity survives an arbitrary rescaling of the moving part. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {E : Type} [Field E] {c : ℝ →+* E} {D F : E → E} {q u v : Idx → E}


open MvPolynomial
lemma Joint.eval {K : Subring E} {z w : E} (u : ∀ a, c a∈K)
    (e : ∀ i, Joint K z w (q i) (v i)) (p : R) :
    Joint K z w (eval₂ c q p) (eval₂ c v p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval₂_C,eval₂_C];exact Joint.const (u r)
  | add p r a b => rw [eval₂_add,eval₂_add];exact a.add b
  | mul_X p i a => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X];exact a.mul (e i)

lemma Joint.moved {a z : E} (d : Law D) (e : D z=z) (n : z≠0)
    (l : D (D a)=D a) (b : E) : Joint d.ker z (b*z) a (a+(b-1)*D a) := by
  have h := congrArg D (div_mul_cancel₀ (D a) n)
  rw [prodD d,e,div_mul_cancel₀ _ n,l,add_eq_right] at h
  have r : D a/z∈d.ker := (mul_eq_zero.mp h).resolve_right n
  have k : a-D a∈d.ker := by
    change D (a-D a)=0
    rw [d.sub,l,sub_self]
  have v : Joint d.ker z (b*z) ((a-D a)+D a/z*z) ((a-D a)+D a/z*(b*z)) :=
    (Joint.const k).add ((Joint.const r).mul Joint.pair)
  rw [mul_left_comm (D a/z) b,div_mul_cancel₀ _ n,sub_add_cancel] at v
  convert v using 1
  ring

theorem eigen [CharZero E] (d : Delta c D) (g : D ∘ D ∘ q=D ∘ q)
    {p : R} (e : eval₂ c q p=0) (b : E) :
    eval₂ c (q+(b-1) • (D ∘ q)) p=0 := by
  by_cases h : D ∘ q=0
  · rw [h,smul_zero,add_zero,e]
  have w : ∃ i, D (q i)≠0 := by
    by_contra! v
    exact h (funext v)
  obtain ⟨i,n⟩ := w
  have z : D (D (q i))=D (q i) := congrFun g i
  apply Joint.special (z:=D (q i)) (w:=b*D (q i)) d.law (z.trans_ne n) _ e
  exact Joint.eval (K:=d.law.ker) d.fixed
    (fun j => Joint.moved d.law z n (congrFun g j) b) p

end
end Three.Stretch
