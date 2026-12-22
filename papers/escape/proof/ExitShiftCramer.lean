import ExitPartialFinal

/-! Independence is used only through three scalar equations. -/
namespace Three.ExitShift
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate ExitPartial
variable {E : Type} [Field E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ} {f : Form}


theorem zero_vector (U V Y L : Edge→E) (d : vol U V Y≠0)
    (a : weigh U L=0) (b : weigh V L=0) (c : weigh Y L=0) :
    ∀ i,L i=0 := by
  intro i
  apply mul_left_cancel₀ d
  rw [mul_zero]
  suffices q : vol U V Y*L i=blade V Y i*weigh U L+blade Y U i*weigh V L+
      blade U V i*weigh Y L by rw [q,a,b,c];ring
  cases i <;> simp only [vol,weigh,blade] <;> ring

def shift (k : ℝ →+* E) (Z U V : Edge→E) (a b : ℝ) (i : Edge) :=
  Z i + k a * U i + k b * V i

def vanishes (k : ℝ →+* E) (s : E) (Z U V : Edge→E) (f : Form) : Prop :=
  ∀ a b,value k s (shift k Z U V a b) f=0

lemma first_two (h : vanishes k s Z U V f) (x y : ℝ) :
    weigh U (grad (value k s (shift k Z U V x y)) f)=0 ∧
    weigh V (grad (value k s (shift k Z U V x y)) f)=0 := by
  constructor
  · apply vanish
    intro t
    have e : ExitPartial.slide (shift k Z U V x y) U (k t)=shift k Z U V (x+t) y := by
      funext j
      simp only [ExitPartial.slide,shift,map_add]
      ring
    rw [e,h _ _]
  apply vanish
  intro t
  have e : ExitPartial.slide (shift k Z U V x y) V (k t)=shift k Z U V x (y+t) := by
    funext j
    simp only [ExitPartial.slide,shift,map_add]
    ring
  rw [e,h _ _]

end
end Three.ExitShift
