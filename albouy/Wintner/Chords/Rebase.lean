module

public import Chords.View

/-! A change of reference triangle preserves all differential constants. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

namespace Wedge
variable {u v : ι→F} {X Y : V F}

omit [IsStrictOrderedRing F] in
theorem construct (w : Chart D q X Y x y) (free : (q a - q b) ⨯₃ (q c - q b) ≠0)
    (g : ∀ i,q i-q b=u i • (q a-q b)+v i • (q c-q b))
    (h : ∀ i,0≤u i) (k : ∀ i,0≤v i) : Wedge D q a b c u v := by
  obtain ⟨r,s,f,l⟩ := w.reframe free
  have e (i) : r i=u i ∧ s i=v i := by
    have o : (r i-u i) • (q a-q b)+(s i-v i) • (q c-q b)=0 := by
      have t := (l i).symm.trans (g i)
      rw [sub_smul,sub_smul,sub_add_sub_comm,t,sub_self]
    exact ⟨sub_eq_zero.mp (independent free o).1,sub_eq_zero.mp (independent free o).2⟩
  have z : u b=0 ∧ v b=0 := independent free (by rw [←g,sub_self])
  rw [show r=u by exact funext fun i => (e i).1,show s=v by exact funext fun i => (e i).2] at f
  exact ⟨f,z.1,z.2,h,k⟩

theorem next (p : Wedge D q a b c x y) (pos : 0<y d)
    (lower : ∀ i,0≤1-x i+(x d-1)/y d*y i) :
    Wedge D q b a d (fun i => 1-x i+(x d-1)/y d*y i) (fun i => y i/y d) := by
  apply construct p.chart _ _ lower (fun i => div_nonneg (p.py i) pos.le)
  · have g : q b-q a= -(q a-q b) := (neg_sub _ _).symm
    have t : q d-q a=(x d-1) • (q a-q b)+y d • (q c-q b) := by
      rw [sub_smul,one_smul,sub_add_eq_add_sub,←p.coords d,sub_sub_sub_cancel_right]
    rw [g,t,map_neg crossProduct,LinearMap.neg_apply,map_add,map_smul,map_smul,cross_self,
      smul_zero,zero_add,neg_ne_zero]
    exact smul_ne_zero pos.ne' p.chart.free
  intro i
  rw [←sub_sub_sub_cancel_right (q i) (q a) (q b),←sub_sub_sub_cancel_right (q d) (q a) (q b),
    p.coords d,p.coords i,show q b-q a= -(q a-q b) from (neg_sub _ _).symm]
  ext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Wedge
end Chords
