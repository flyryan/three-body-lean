module

public import Four.Moving

/-! An exposed corner, with both boundary rays rescaled independently. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

structure Wedge (D : Derivation ℤ F F) (q : Row ι F) (a b c : ι) (x y : ι→F) : Prop where
  chart : Chart D q (q a-q b) (q c-q b) x y
  bx : x b=0
  by0 : y b=0
  px : ∀ i,0≤x i
  py : ∀ i,0≤y i

namespace Wedge
variable (p : Wedge D q a b c x y)
include p
omit [IsStrictOrderedRing F]

theorem coords (i) : q i-q b = x i • (q a-q b) + y i • (q c-q b) := by
  simpa only [p.bx,p.by0,sub_zero] using p.chart.repr i b

theorem flip : Wedge D q c b a y x where
  chart := {
    free := by rw [←cross_anticomm,neg_ne_zero];exact p.chart.free
    da := p.chart.db
    db := p.chart.da
    repr := fun i j => (p.chart.repr i j).trans (add_comm _ _)}
  bx := p.by0
  by0 := p.bx
  px := p.py
  py := p.px

theorem unit : x a=1 ∧ y a=0 := by
  have h : (x a-1) • (q a-q b)+y a • (q c-q b)=0 := by
    rw [sub_smul,one_smul,sub_add_eq_add_sub,←p.coords a,sub_self]
  have g := independent p.chart.free h
  exact ⟨sub_eq_zero.mp g.1,g.2⟩

theorem ax : x a=1 := p.unit.1
theorem ay : y a=0 := p.unit.2
theorem cx : x c=0 := p.flip.ay
theorem cy : y c=1 := p.flip.ax

theorem ii (h : Apart q) (hx : x i=x j) (hy : y i=y j) : i=j := by
  by_contra n
  exact (sub_ne_zero.mpr (h i j n)) (by
    rw [p.chart.repr i j,hx,hy,sub_self,sub_self,zero_smul,zero_smul,add_zero])

theorem tilt (s : r ∈ still D) :
    Chart D q ((q a-q b)-r • (q c-q b)) (q c-q b) x (fun i => y i+r*x i) := by
  refine ⟨?_,p.chart.da,fun i => (still D).add_mem (p.chart.db i)
    ((still D).mul_mem s (p.chart.da i)),?_⟩
  · rw [map_sub crossProduct,LinearMap.sub_apply,map_smul crossProduct,LinearMap.smul_apply,cross_self,smul_zero,sub_zero]
    exact p.chart.free
  intro i j
  rw [p.chart.repr i j]
  module

end Wedge

structure SystemOn (D : Derivation ℤ F F) (q : Row ι F) (m : ι→F)
    [Fintype ι] [Roots F] : Prop where
  run : Flow D q m
  leans : Leaves D q
  count : 3 < Fintype.card ι

end Chords
