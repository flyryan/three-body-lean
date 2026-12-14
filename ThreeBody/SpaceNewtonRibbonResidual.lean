module

public import ThreeBody.SpaceNewtonRibbonPath

/-! # Packed integer tests for inverse distances and the full Newton acceleration -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}

/-- An auxiliary distance D, the ratio h/D, and the coefficient h²/D³.
All are real polynomials in the affine step coordinate and the parameter. -/
structure Lens where
  distance : Table
  ratio : Table
  factor : Table

structure Sheet where
  layout : Layout
  span : Coeff
  position : Net
  optics : Bodies Lens

def Lens.compile (L : Layout) (f : Lens) : Cipher :=
  (Code.rect L.bits L.stride f.distance,Code.rect L.bits L.stride f.ratio,
    Code.rect L.bits L.stride f.factor)

def Lens.test (H : Screen) (R : ℕ) (h : Code) (u f : Cipher) : Bool :=
  H.accepts ((square u).minus f.1.sq) &&
  H.accepts ((f.1.prod f.2.1).minus (h.times R)) &&
  H.accepts ((f.1.prod f.2.2).minus f.2.1.sq)

def vectorPass (H : Screen) (u : Cipher) : Bool :=
  H.accepts u.1 && H.accepts u.2.1 && H.accepts u.2.2

def filledForce (q f : Cipher) : Cipher := map3 (Code.prod f.2.2) q

def balance (J : Whole) (R : ℕ) (w a : Cloud) : Cloud :=
  let k : ℤ := (J.den:ℤ) * R
  let sum := zip3 Code.plus
  let sub := zip3 Code.minus
  let mul (m : ℤ) := map3 (Code.times m)
  (sub (sum (mul J.b w.1) (mul J.c w.2.2)) (mul k a.1),
   sub (sub (mul J.c w.2.1) (mul J.a w.1)) (mul k a.2.1),
   sub (sub (mul (-J.a) w.2.2) (mul J.b w.2.1)) (mul k a.2.2))

def circuit (H : Screen) (J : Whole) (R : ℕ) (h : Code) (q f a : Cloud) : Bool :=
  Lens.test H R h q.1 f.1 &&
  Lens.test H R h q.2.1 f.2.1 &&
  Lens.test H R h q.2.2 f.2.2 &&
    (let d := balance J R (zip3 filledForce q f) a
     vectorPass H d.1 && vectorPass H d.2.1 && vectorPass H d.2.2)

def Sheet.lenses (g : Sheet) := map3 (Lens.compile g.layout) g.optics
def Sheet.edges (g : Sheet) := sides (g.layout.encode g.position)
def Sheet.clockCode (g : Sheet) := Code.row g.layout.bits g.span
def Sheet.secondCode (g : Sheet) := g.layout.encode (nextTime (nextTime g.position))
def Sheet.defect (L₀ : Law) (R : ℕ) (g : Sheet) : Cloud :=
  balance (clear L₀) R (zip3 filledForce g.edges g.lenses) g.secondCode

/-- The proposal need not come from a Taylor method. This Boolean makes
eighteen exact scalar checks on the submitted polynomials. -/
@[noinline] def Sheet.test (L₀ : Law) (R : ℕ) (g : Sheet) : Bool :=
  circuit g.layout.screen (clear L₀) R g.clockCode g.edges g.lenses g.secondCode

variable {g : Sheet} {W₀ : Triple3} {f w₀ a₀ : Cloud} {h₀ : Code} {j₀ : Whole}

lemma Sheet.lens_test (ht : g.test L₀ R = true) (i : Pair) :
    Lens.test g.layout.screen R g.clockCode (pick i g.edges) (pick i g.optics |>.compile g.layout) = true := by
  simp only [Sheet.test,circuit,Bool.and_eq_true] at ht
  cases i
  · exact ht.1.1.1
  · exact ht.1.1.2
  exact ht.1.2

lemma Sheet.vector_test (ht : g.test L₀ R = true) :
    vectorPass g.layout.screen (g.defect L₀ R).1 = true ∧
    vectorPass g.layout.screen (g.defect L₀ R).2.1 = true ∧
    vectorPass g.layout.screen (g.defect L₀ R).2.2 = true := by
  simp only [Sheet.test,circuit,Bool.and_eq_true] at ht
  exact ⟨ht.2.1.1,ht.2.1.2,ht.2.2⟩

lemma read_balance (hl : L₀.Matches M₀) (hw : Read L x t w₀ W₀) (ha : Read L x t a₀ A) :
    Read L x t (balance (clear L₀) R w₀ a₀)
      (((clear L₀).den:ℝ) • gravity M₀ W₀ - (((clear L₀).den:ℝ)*R) • A) := by
  let J := clear L₀
  let k : ℤ := J.den * (R:ℤ)
  have r₁ := ((hw.1.times J.b).add (hw.2.2.times J.c)).sub (ha.1.times k)
  have r₂ := ((hw.2.1.times J.c).sub (hw.1.times J.a)).sub (ha.2.1.times k)
  have r₃ := ((hw.2.2.times (-J.a)).sub (hw.2.1.times J.b)).sub (ha.2.2.times k)
  have hj := clear_eq L₀
  have he : (k:ℝ) = (J.den:ℝ)*R := by unfold k; push_cast; rfl
  simp only [he,J,Int.cast_neg,hj.1,hj.2.1,hj.2.2,hl.1,hl.2.1,hl.2.2] at r₁ r₂ r₃
  unfold Read gravity balance
  refine ⟨?_,?_,?_⟩
  · convert r₁ using 1
    simp only [Prod.fst_sub,Prod.smul_fst]
    module
  · convert r₂ using 1
    simp only [Prod.snd_sub,Prod.fst_sub,Prod.smul_fst,Prod.smul_snd]
    module
  · convert r₃ using 1
    simp only [Prod.snd_sub,Prod.smul_snd]
    module

lemma pass_bound {c₀ : Cipher} (hu : Read3 L x t c₀ u) (hp : 0 < L.bits)
    (hpass : vectorPass L.screen c₀ = true) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖u‖ ≤ 3*(L.tol:ℝ) := by
  simp only [vectorPass,Bool.and_eq_true] at hpass
  have h₁ := Layout.ok hu.1 hp hpass.1.1 hx ht
  have h₂ := Layout.ok hu.2.1 hp hpass.1.2 hx ht
  have h₃ := Layout.ok hu.2.2 hp hpass.2 hx ht
  linarith [norm_le_abs u]

end Ribbon

end Newton

end ThreeBody.Space
