module

public import ThreeBody.SpaceFlyoutWaveInverse

/-! # Exact fields and real and imaginary parts in the jet arithmetic -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Jet
variable {C : Config} {a d : Jet}
def ofMode (m : Mode) : Jet := pure (Series.term 0 (Row.atom m))
def rat (q : ℚ) : Jet := pure (Series.term 0 (Row.number q))

def i : Jet := ofMode {i:=true}
def left : Jet := ofMode {a:=1}
def right : Jet := ofMode {b:=1}
def speed : Jet := ofMode {e:=1}
def spin : Jet := ofMode {k:=1}
def distance : Jet := pure (Series.term 1 1)
def realPart (d : Jet) := (scale (1/2) (d + d.bar)).cut
def imagPart (C : Config) (d : Jet) := (scale (1/2) (mul C i (d.bar - d))).cut



lemma ofMode_ok (C : Config) (x : State) (b : ℝ) (m : Mode) : (ofMode m).Holds C x b (m.val x) := by
  apply (pure_val C x b _).revalue
  simp [Series.term_val,Row.atom_val]

lemma rat_ok (C : Config) (x : State) (b : ℝ) (q : ℚ) : (rat q).Holds C x b (q:ℂ) := by
  apply (pure_val C x b _).revalue
  simp [Series.term_val,Row.number_val]

lemma i_ok (C : Config) (x : State) (b : ℝ) : i.Holds C x b Complex.I := by
  apply (ofMode_ok C x b _).revalue
  simp [Mode.val,Mode.sign]

lemma left_ok (C : Config) (x : State) (b : ℝ) : left.Holds C x b x.A := by
  apply (ofMode_ok C x b _).revalue
  simp [Mode.val,Mode.sign]

lemma right_ok (C : Config) (x : State) (b : ℝ) : right.Holds C x b x.B := by
  apply (ofMode_ok C x b _).revalue
  simp [Mode.val,Mode.sign]

lemma spin_ok (C : Config) (x : State) (b : ℝ) : spin.Holds C x b x.K := by
  apply (ofMode_ok C x b _).revalue
  simp [Mode.val,Mode.sign]

lemma speed_ok (C : Config) (x : State) (b : ℝ) : speed.Holds C x b x.S := by
  apply (ofMode_ok C x b _).revalue
  simp [Mode.val,Mode.sign]

lemma distance_ok (C : Config) (x : State) (b : ℝ) : distance.Holds C x b x.Z := by
  apply (pure_val C x b _).revalue
  simp [Series.term_val,Row.one_val]



lemma Holds.realPart (ha : a.Holds C x b z) :
    a.realPart.Holds C x b (z.re:ℂ) := by
  apply (((ha.add ha.bar).scale (1/2)).cut).revalue
  apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

lemma Holds.imagPart (ha : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p) :
    (imagPart C a).Holds C x b (z.im:ℂ) := by
  apply ((((i_ok C x b).mul (ha.bar.sub ha) hx hp).scale (1/2)).cut).revalue
  apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

end Jet

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
