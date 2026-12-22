import ExitRankFinal

/-! An extra variable for time. -/
namespace Three.ExitPartial
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate 
variable {E : Type} [CommRing E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ}


abbrev Index := Option Edge
abbrev Form := MvPolynomial Index ℝ

def point (s : E) (Z : Edge→E) : Index→E
  | none => s
  | some i => Z i

def value (k : ℝ →+* E) (s : E) (Z : Edge→E) : Form →+* E :=
  eval₂Hom k (point s Z)

lemma const (k : ℝ →+* E) (s : E) (Z : Edge→E) (x : ℝ) :
    value k s Z (C x)=k x := eval₂Hom_C _ _ _

lemma at_time (k : ℝ →+* E) (s : E) (Z : Edge→E) :
    value k s Z (X none)=s := eval₂Hom_X' _ _ _

lemma coord (k : ℝ →+* E) (s : E) (Z : Edge→E) (i : Edge) :
    value k s Z (X (some i))=Z i := eval₂Hom_X' _ _ _

def grad (φ : Form →+* E) (f : Form) (i : Edge) := φ (pderiv (some i) f)

def first (φ : Form →+* E) (e : E) (V : Edge→E) (f : Form) :=
  e * φ (pderiv none f) + weigh V (grad φ f)

lemma diff (φ : Form →+* E) (e : E) (V : Edge→E) :
    Rule φ (first φ e V) := by
  constructor
  · intro f g
    simp only [first,weigh,grad,map_add]
    ring
  intro f g
  simp only [first,weigh,grad,pderiv_mul,map_add,map_mul]
  ring

lemma slots (φ : Form →+* E) (e : E) (V : Edge→E) (i : Index) :
    first φ e V (X i)=point e V i := by
  have g (j : Index) : φ (pderiv j (X i)) = if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst j
      simp
    rw [pderiv_X_of_ne h,map_zero,ite_eq_right h]
  simp only [first,weigh,grad,g]
  rcases i with _|i
  · simp [point]
  cases i <;> simp [point]

end
end Three.ExitPartial
