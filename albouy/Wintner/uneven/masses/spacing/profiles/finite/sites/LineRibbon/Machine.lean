module

public import LineRibbon.Terms

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


def verify (n D : ℕ) (f : Expr) :=
  (endpoint plan n).ok && zeroTest (integer D*volumeRow plan n-f)

variable {s : Data} {x : Positions} {n D : ℕ} {f : Expr}

lemma verified (h : Entry s) (w : Law s x) (b : verify n D f=true) :
    val (edge (assign s) 0 0) f=0 := by
  obtain ⟨a,c⟩:=Bool.and_eq_true _ _ |>.mp b
  rw [←eq_of_test _ _ _ c,eval_mul,volume_zero h.rows w a, mul_zero]

def clk := atom 5
def trans := atom 7
def vert := atom 11

lemma clock (s : Data) : val (edge (assign s) 0 0) clk=s.a :=
  letter _ 5 (by decide) _ _

lemma transverse (s : Data) : val (edge (assign s) 0 0) trans=s.wide :=
  letter _ 7 (by decide) _ _

lemma axial (s : Data) : val (edge (assign s) 0 0) vert=s.high :=
  letter _ 11 (by decide) _ _

def lift (s : Data) (q : ℝ) := wrap q (assign s)

def term (t : Form) (k : ℕ) := poly t*trans^k

lemma eval_weigh (s : Data) (q x : ℝ) (h : q*x=s.wide) {k : ℕ}
    {t : Form} (z : fits k t=true) :
    val (edge (assign s) 0 0) (term t k)=weigh q (lift s q) k t*x^k := by
  rw [term,eval_mul,eval_pow,transverse,eval_poly z,lift,unwrap _ _ z,←h,mul_pow]
  ring

/-- The first four remaining volume equations, grouped by the
degree in the clock multiplier squared and the two metric weights. -/
def linear {K : Type} [CommRing K] (s b a r : K) := s*a+b*r
def plane {K : Type} [CommRing K] (v f u a r w : K) := v*a+f*r+u*w
def conic {K : Type} [CommRing K] (c₀ c₁ c₂ c₃ c₄ a r w : K) :=
  c₀*a^2+c₁*r*a+c₂*r^2+c₃*a*w+c₄*r*w

end

end LineRibbon
