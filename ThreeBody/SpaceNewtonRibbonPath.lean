module

public import ThreeBody.SpaceNewtonRibbonTable

/-! # Polynomial position, tangent and boundary data over the full parameter interval -/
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

abbrev Tip := Bodies Table
abbrev Net := Bodies Tip
abbrev Cipher := Bodies Code
abbrev Cloud := Bodies Cipher

def map3 {α β : Type} (f : α → β) (p : Bodies α) : Bodies β := (f p.1, f p.2.1, f p.2.2)
def zip3 {α β γ : Type} (f : α → β → γ) (p : Bodies α) (q : Bodies β) : Bodies γ :=
  (f p.1 q.1, f p.2.1 q.2.1, f p.2.2 q.2.2)

def atStart (f : Net) : Lines := map3 (map3 left) f
def atEnd (f : Net) : Lines := map3 (map3 right) f
def nextTime (f : Net) : Net := map3 (map3 diff) f
def Layout.encode (L : Layout) (f : Net) : Cloud :=
  map3 (map3 (Code.rect L.bits L.stride)) f

noncomputable def tri (f : Tip) (x t : ℝ) : Fin 3 → ℝ :=
  ![val f.1 x t,val f.2.1 x t,val f.2.2 x t]
noncomputable def tip (f : Tip) (x t : ℝ) : E := WithLp.toLp 2 (tri f x t)
noncomputable def net (f : Net) (x t : ℝ) : Triple3 :=
  (tip f.1 x t,tip f.2.1 x t,tip f.2.2 x t)
noncomputable def atTime (R : ℕ) (f : Net) (x t : ℝ) := (R:ℝ)⁻¹ • net f x t

lemma tri_deriv (f : Tip) (x t : ℝ) : HasDerivAt (tip f x) (tip (map3 diff f) x t) t := by
  have hr : HasDerivAt (tri f x) (tri (map3 diff f) x t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [tri,map3] <;> apply val_deriv
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hr

lemma net_deriv (f : Net) (x t : ℝ) : HasDerivAt (net f x) (net (nextTime f) x t) t :=
  (tri_deriv f.1 x t).prodMk ((tri_deriv f.2.1 x t).prodMk (tri_deriv f.2.2 x t))

lemma atTime_deriv (R : ℕ) (f : Net) (x t : ℝ) :
    HasDerivAt (atTime R f x) (atTime R (nextTime f) x t) t :=
  (net_deriv f x t).const_smul (R:ℝ)⁻¹

lemma net_left (f : Net) (x : ℝ) : net f x 0 = lines (atStart f) x := by
  simp only [net,lines,atStart,map3,tip,tri,val_left,vec,raw]

lemma net_right (f : Net) (x : ℝ) : net f x 1 = lines (atEnd f) x := by
  simp only [net,lines,atEnd,map3,tip,tri,val_right,vec,raw]

def Read3 (L : Layout) (x t : ℝ) (f : Cipher) (u : E) : Prop :=
  Code.Says L.bits L.stride x t f.1 (u 0) ∧
  Code.Says L.bits L.stride x t f.2.1 (u 1) ∧
  Code.Says L.bits L.stride x t f.2.2 (u 2)

def Read (L : Layout) (x t : ℝ) (f : Cloud) (P : Triple3) : Prop :=
  Read3 L x t f.1 P.1 ∧ Read3 L x t f.2.1 P.2.1 ∧ Read3 L x t f.2.2 P.2.2

lemma tip_read (L : Layout) (f : Tip) (x t : ℝ) :
    Read3 L x t (map3 (Code.rect L.bits L.stride) f) (tip f x t) :=
  ⟨val_code _ _ _ _ _,val_code _ _ _ _ _,val_code _ _ _ _ _⟩

lemma net_read (L : Layout) (f : Net) (x t : ℝ) :
    Read L x t (L.encode f) (net f x t) :=
  ⟨tip_read _ _ _ _,tip_read _ _ _ _,tip_read _ _ _ _⟩

variable {L : Layout} {f g : Cipher} {d₀ : Code} {f₀ : Cloud}

lemma Read3.sub (hf : Read3 L x t f u) (hg : Read3 L x t g v) :
    Read3 L x t (zip3 Code.minus f g) (u-v) :=
  ⟨hf.1.minus hg.1,hf.2.1.minus hg.2.1,hf.2.2.minus hg.2.2⟩

lemma Read3.add (hf : Read3 L x t f u) (hg : Read3 L x t g v) :
    Read3 L x t (zip3 Code.plus f g) (u+v) :=
  ⟨hf.1.plus hg.1,hf.2.1.plus hg.2.1,hf.2.2.plus hg.2.2⟩

lemma Read3.smul (hf : Read3 L x t f u) (hd : Code.Says L.bits L.stride x t d₀ y) :
    Read3 L x t (map3 (Code.prod d₀) f) (y • u) :=
  ⟨hd.prod hf.1,hd.prod hf.2.1,hd.prod hf.2.2⟩

lemma Read3.times (hf : Read3 L x t f u) (r : ℤ) :
    Read3 L x t (map3 (Code.times r) f) ((r:ℝ) • u) :=
  hf.smul (Code.says_const r)

def square (f : Cipher) := (f.1.sq.plus f.2.1.sq).plus f.2.2.sq

lemma Read3.square (hf : Read3 L x t f u) :
    Code.Says L.bits L.stride x t (Ribbon.square f) (‖u‖^2) := by
  rw [norm3]
  exact (hf.1.sq.plus hf.2.1.sq).plus hf.2.2.sq

def sides (q : Cloud) : Cloud :=
  (zip3 Code.minus q.2.1 q.1, zip3 Code.minus q.2.2 q.2.1, zip3 Code.minus q.2.2 q.1)

lemma Read.sides (hf : Read L x t f₀ P) : Read L x t (Ribbon.sides f₀) (gaps P) :=
  ⟨hf.2.1.sub hf.1,hf.2.2.sub hf.2.1,hf.2.2.sub hf.1⟩

lemma Read.pick (hf : Read L x t f₀ P) (i : Pair) : Read3 L x t (Newton.pick i f₀) (Newton.pick i P) := by
  cases i
  · exact hf.1
  · exact hf.2.1
  exact hf.2.2

end Ribbon

end Newton

end ThreeBody.Space
