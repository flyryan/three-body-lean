import ExitPolarData

/-! No inverse-time coefficient on any sheet. -/
namespace Three.ExitPolar
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitAlphabet ExitHermite ExitPair ExitTrace ExitExtra
variable {A B : Type} [CommRing A] [CommRing B]
  {E : Type} [Field E] {s r z : E} {a b h c q u v x y w : E} {d : E → E} {e f : Edge}


lemma quiet_side (e f : Edge) (ε : Edge → ℝ) (a b c q u x : ℝ) :
    pulse ε (side (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
      (MvPolynomial.C q) (MvPolynomial.C u) (MvPolynomial.C x) (face e) (face f))=0 := by
  simp [side,face,sq,(rule ε).add,(rule ε).sub,(rule ε).mul,ExitWave.neg,
    start_X,pulse_X,pulse_C,start_C,nextAt,lead]

theorem silent (e f : Edge) (a b c q u v x y w : ℝ) :
    quiet (form e f a b c q u v x y w) := by
  intro ε
  rw [form,pair,←map_neg,(rule ε).add,(rule ε).add,quiet_side,quiet_side]
  simp [face,(rule ε).mul,pulse_X,pulse_C,nextAt]

end
end Three.ExitPolar
