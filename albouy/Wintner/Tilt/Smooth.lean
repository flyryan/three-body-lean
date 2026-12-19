module

public import Tilt.Clock
public import Mathlib.Algebra.Order.Field.Subfield

/-! The ordered differential field attached to a clock. -/
@[expose] public section
noncomputable section
namespace Tilt.Clock
open Filter Set Topology
open scoped ContDiff

variable (C : Clock)

def raw (f : ℝ → ℝ) : C.Base := ↑f
def Good (f : ℝ → ℝ) : Prop := ∀ᶠ t in C.atU, ContDiffAt ℝ ∞ f t

theorem raw_eq {f g : ℝ → ℝ} : C.raw f = C.raw g ↔ ∀ᶠ t in C.atU, f t = g t :=
  Germ.coe_eq

theorem raw_ne {f : ℝ → ℝ} (h : C.raw f ≠ 0) : ∀ᶠ t in C.atU, f t ≠ 0 :=
  (C.U.em fun t => f t = 0).resolve_left fun e => h ((C.raw_eq (g:=fun _ => 0)).mpr e)

theorem raw_lt {f g : ℝ → ℝ} : C.raw f < C.raw g ↔ ∀ᶠ t in C.atU, f t < g t :=
  Germ.coe_lt

theorem good_const (z : ℝ) : C.Good (fun _ => z) := Eventually.of_forall fun _ => contDiffAt_const

def smooth : Subfield C.Base where
  carrier := {x | ∃ f : ℝ → ℝ, C.Good f ∧ C.raw f = x}
  zero_mem' := ⟨_,C.good_const 0,rfl⟩
  one_mem' := ⟨_,C.good_const 1,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨-f,h.mono fun _ g => g.neg,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f+g,(h.and k).mono fun _ e => e.1.add e.2,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f*g,(h.and k).mono fun _ e => e.1.mul e.2,rfl⟩
  inv_mem' := by
    rintro _ ⟨f,h,rfl⟩
    by_cases e : C.raw f = 0
    · rw [e,inv_zero]
      exact ⟨_,C.good_const 0,rfl⟩
    exact ⟨f⁻¹,(h.and (C.raw_ne e)).mono fun _ a => a.1.inv a.2,rfl⟩

abbrev FieldAt := ↥C.smooth

def val (f : ℝ → ℝ) (h : C.Good f) : C.FieldAt := ⟨C.raw f, f,h,rfl⟩

def embed : ℝ →+* C.FieldAt where
  toFun x := C.val _ (C.good_const x)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

instance alg : Algebra ℝ C.FieldAt := C.embed.toAlgebra

theorem repr (x : C.FieldAt) : ∃ f, ∃ h : C.Good f, C.val _ h = x := by
  obtain ⟨f,h,g⟩ := x.property
  exact ⟨f,h,Subtype.ext g⟩

theorem positive_sqrt (x : C.FieldAt) (hx : 0 < x) :
    ∃ y : C.FieldAt, 0 < y ∧ y^2 = x := by
  obtain ⟨f,h,rfl⟩ := C.repr x
  have pos : ∀ᶠ t in C.atU, 0 < f t := (C.raw_lt (f:=fun _ => 0) (g:=f)).mp hx
  have a : C.Good (fun t => √(f t)) := (h.and pos).mono fun _ e => e.1.sqrt e.2.ne'
  exact ⟨C.val _ a, (C.raw_lt (f:=fun _ => 0) (g:=fun t => √(f t))).mpr
    (pos.mono fun _ ht => Real.sqrt_pos.mpr ht), Subtype.ext
    ((C.raw_eq (f:=fun t => √(f t)^2) (g:=f)).mpr (pos.mono fun _ ht => Real.sq_sqrt ht.le))⟩

end Tilt.Clock
