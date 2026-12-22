import ExitExtraFinal

/-! First and mixed variations of two edge factors. -/
namespace Three.ExitPolar
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitAlphabet ExitHermite ExitPair ExitTrace ExitExtra
variable {A B : Type} [CommRing A] [CommRing B]
  {E : Type} [Field E] {s r z : E} {a b h c q u v x y w : E} {d : E → E} {e f : Edge}


def side (a b c q u x : A) (p r : Fin 4 → A) :=
  a*(x*p 2-u*p 3)*(b*c*r 0-q*r 1) +
  (-u*a^2*p 2-x*p 3)*(b*q*r 0+c*r 1)

def pair (a b c q u v x y w : A) (p r : Fin 4 → A) :=
  side a b c q u x p r + side b a c (-q) v y r p + w*p 1*r 1

def face (e : Edge) (j : Fin 4) : Expr := MvPolynomial.X (e,j)

def slots (p : Slot → A) (e : Edge) (j : Fin 4) := p (e,j)

def form (e f : Edge) (a b c q u v x y w : ℝ) : Expr :=
  pair (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.C q)
    (MvPolynomial.C u) (MvPolynomial.C v) (MvPolynomial.C x) (MvPolynomial.C y)
    (MvPolynomial.C w) (face e) (face f)

lemma pair_map (i : A →+* B) (a b c q u v x y w : A) (p r : Fin 4 → A) :
    i (pair a b c q u v x y w p r)=
      pair (i a) (i b) (i c) (i q) (i u) (i v) (i x) (i y) (i w) (i ∘ p) (i ∘ r) := by
  simp only [pair,side,map_mul,map_add,map_sub,map_neg,map_pow,Function.comp_apply]

lemma run_form (k : ℝ →+* E) (s : E) (r : Edge → E) (d : Edge → ℝ)
    (e f : Edge) (a b c q u v x y w : ℝ) :
    run k s r d (form e f a b c q u v x y w)=
      pair (k a) (k b) (k c) (k q) (k u) (k v) (k x) (k y) (k w)
        (slots (input k s r d) e) (slots (input k s r d) f) := by
  have t (i : Edge) : (run k s r d) ∘ face i=slots (input k s r d) i :=
    funext (fun _=> run_X ..)
  simp only [form,pair_map,run_C,t]

end
end Three.ExitPolar
