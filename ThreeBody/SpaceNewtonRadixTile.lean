module

public import ThreeBody.SpaceNewtonRadixMatrix
public import ThreeBody.SpaceNewtonRibbonPole
public import ThreeBody.SpaceNewtonTightBudget

/-! # Finite computation for a packed univariate Newton orbit. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

open Local Search

structure Tile where
  spec : Spec
  bias : ℕ
  scale : ℕ
  ticks : ℕ
  q : Set9
  uvw : Set9
  qSlack : ℕ
  vSlack : ℕ

namespace Tile

def chart (g : Tile) : Layout := ⟨g.spec.bits,1,g.bias,2*g.spec.slots+8⟩
def span (g : Tile) : ℚ := (g.ticks:ℚ)/g.scale
def dq (g : Tile) : ℚ := (g.qSlack:ℚ)/g.scale
def dv (g : Tile) : ℚ := (g.vSlack:ℚ)/g.scale
def error (g : Tile) := g.chart.error g.scale
def tangent (g : Tile) := slope9 g.spec g.q
def second (g : Tile) := slope9 g.spec.trim g.tangent
def edges (g : Tile) := sides (encode9 g.spec g.q)
def lenses (g : Tile) := encode9 g.spec g.uvw
def secondCode (g : Tile) := encode9 g.spec.trim.trim g.second
def clockCode (g : Tile) := Code.const (g.ticks:ℤ)

def shapes (g : Tile) : Bool :=
  g.spec.test && g.spec.trim.test && g.spec.trim.trim.test &&
  digitsOK g.spec g.q && digitsOK g.spec g.uvw

def polynomials (J : Whole) (g : Tile) : Bool :=
  circuit g.chart.screen J g.scale g.clockCode g.edges g.lenses g.secondCode

def lower (g : Tile) (u : Word) : ℚ := (u.low g.spec:ℚ)/g.scale
def guard (g : Tile) (u : Word) : ℚ := 9999/10000 * g.lower u
def ready (γ : ℚ) (g : Tile) (r : Bodies Word) : Bool :=
  γ ≤ g.guard r.1 && g.guard r.1 + 2*g.dq + g.error/γ ≤ g.lower r.1 &&
  (r.2.1.code g.spec).mass ≤ g.scale && (r.2.2.code g.spec).mass ≤ g.scale

def guards (γ : ℚ) (g : Tile) : Bool :=
  0 < g.scale && 0 < g.ticks && g.ticks ≤ g.scale && ok3 (ready γ g) g.uvw

def readPoint (R : ℕ) (r : ℚ) (u : Bodies ℤ) : Search.Point :=
  let f := fun n : ℤ => r⁻¹ * ((R:ℚ)⁻¹ * (n:ℚ))
  ![f u.1,f u.2.1,f u.2.2]
def readAll (R : ℕ) (r : ℚ) := map3 (readPoint R r)
def base (g : Tile) := readAll g.scale 1 (start9 g.spec g.q)
def speed (g : Tile) := readAll g.scale g.span (start9 g.spec.trim g.tangent)

def after (g : Tile) (b : Box) : Box where
  time := b.time + g.span
  q := readAll g.scale 1 (finish9 g.spec g.q)
  v := readAll g.scale g.span (finish9 g.spec.trim g.tangent)
  eq := g.dq
  ev := g.dv

def growth (L : Law) (g : Tile) : ℚ :=
  let a := g.guard g.uvw.1.1
  let b := g.guard g.uvw.2.1.1
  let c := g.guard g.uvw.2.2.1
  g.span^2 * max (4*(L.b/a^3+L.c/c^3))
    (max (4*(L.c/b^3+L.a/a^3)) (4*(L.a/c^3+L.b/b^3)))

def expense (L : Law) (γ : ℚ) (g : Tile) : ℚ :=
  3*g.error + L.total*(charge g.error γ)

def qStart (g : Tile) (b : Box) := b.eq + delta b.q g.base
def vStart (g : Tile) (b : Box) := g.span * (b.ev + delta b.v g.speed)

def price (L : Law) (γ : ℚ) (b : Box) (g : Tile) : Tight.Price :=
  let C := g.growth L
  let J := g.expense L γ
  let a := g.qStart b + 1/g.scale
  let v := g.vStart b
  let c := J + C*a
  let d := C*v
  let e := C*(12*c+4*d)/(12-C)
  ⟨C,J,a,v,c,d,e⟩

def meter (g : Tile) : Panel := ⟨g.scale,g.span,0,g.dq,g.dv,(([],[],[]),([],[],[]),([],[],[])),([],[],[])⟩

def covered (L : Law) (γ : ℚ) (b : Box) (g : Tile) : Bool :=
  decide ((g.price L γ b).Fits g.meter)

def check (L : Law) (γ : ℚ) (b : Box) (g : Tile) : Bool :=
  g.shapes && g.polynomials (clear L) && g.guards γ && g.covered L γ b

structure Safe (g : Tile) : Prop where
  spec : g.spec.Safe
  once : g.spec.trim.Safe
  twice : g.spec.trim.trim.Safe
  body : Clean g.spec g.q
  optics : Clean g.spec g.uvw

lemma safe {g : Tile} (h : g.shapes = true) : g.Safe := by
  simp only [shapes,Bool.and_eq_true] at h
  have ha := Spec.safe_of_test h.1.1.1.1
  exact ⟨ha,Spec.safe_of_test h.1.1.1.2,Spec.safe_of_test h.1.1.2,
    clean_of_ok ha h.1.2,clean_of_ok ha h.2⟩

end Tile

end Radix

end Newton

end ThreeBody.Space
