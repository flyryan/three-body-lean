import ExitShiftCramer

/-! The third direction from a derivation which fixes the translating plane. -/
namespace Three.ExitShift
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate ExitPartial
variable {E : Type} [Field E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ} {f : Form}


lemma under (l : Clock k D s) (w : variation D s W)
    (a : ∀ i,rigid D s (U i)) (b : ∀ i,rigid D s (V i)) (x y : ℝ) :
    W ∘ shift k Z U V x y=W ∘ Z := by
  have e (x : ℝ) : W (k x)=0:=w.2.1 _ (l.real _)
  funext j
  simp only [Function.comp_apply,shift,w.1.add,prodD w.1,e,a j _ w,b j _ w,
    zero_mul,mul_zero,add_zero]

lemma third (l : Clock k D s) (w : variation D s W)
    (a : ∀ i,rigid D s (U i)) (b : ∀ i,rigid D s (V i))
    (h : vanishes k s Z U V f) (x y : ℝ) :
    weigh (W ∘ Z) (grad (value k s (shift k Z U V x y)) f)=0 := by
  have e (x : ℝ) : W (k x)=0:=w.2.1 _ (l.real _)
  have g:=in_field k s (shift k Z U V x y) w.1 e f
  rw [h _ _,w.1.zero,w.2.2,zero_mul,zero_add,under l w a b] at g
  exact g.symm

theorem stable (l : Clock k D s) (w : variation D s W)
    (a : ∀ i,rigid D s (U i)) (b : ∀ i,rigid D s (V i))
    (q : vol U V (W ∘ Z)≠0) (h : vanishes k s Z U V f) (i : Index) :
    vanishes k s Z U V (pderiv i f) := by
  intro x y
  obtain ⟨p,r⟩:=first_two h x y
  have g:=zero_vector _ _ _ _ q p r (third l w a b h x y)
  cases i with
  | some i => exact g i
  | none =>
    have t:=in_field k s (shift k Z U V x y) l.law l.real f
    rw [h _ _,l.law.zero,l.step,one_mul] at t
    simpa only [weigh,g,mul_zero,add_zero] using t.symm

end
end Three.ExitShift
