module

public import Tilt.Smooth
public import Tilt.Model

/-! Differentiation agrees with physical time on all smooth representatives. -/
@[expose] public section
noncomputable section
namespace Tilt.Clock
open Filter Topology
open scoped ContDiff
variable {C : Clock} {f g : ℝ → ℝ}

theorem Good.diff (h : C.Good f) : ∀ᶠ t in C.atU, DifferentiableAt ℝ f t :=
  h.mono fun _ ht => ht.differentiableAt (by simp)

theorem Good.deriv (h : C.Good f) : C.Good (deriv f) :=
  h.mono fun _ ht => ht.derivWithin (le_refl _)

theorem Good.add (h : C.Good f) (k : C.Good g) : C.Good (f+g) :=
  (h.and k).mono fun _ e => e.1.add e.2

theorem Good.mul (h : C.Good f) (k : C.Good g) : C.Good (f*g) :=
  (h.and k).mono fun _ e => e.1.mul e.2

variable (C)

def rate (x : C.FieldAt) : C.FieldAt :=
  C.val _ ((C.repr x).choose_spec.choose.deriv)

theorem rate_val (h : C.Good f) : C.rate (C.val f h) = C.val _ h.deriv := by
  have g := (C.repr (C.val f h)).choose_spec
  exact Subtype.ext (C.deriv_agree (congrArg Subtype.val g.choose_spec)
    g.choose.diff h.diff)

theorem rate_at (h : C.Good f) (d : ∀ᶠ t in C.atU, HasDerivAt f (g t) t) :
    ↑(C.rate (C.val f h)) = C.raw g := by
  rw [C.rate_val h]
  exact C.raw_eq.mpr (d.mono fun _ e => e.deriv)

theorem rate_add (x y : C.FieldAt) : C.rate (x+y) = C.rate x + C.rate y := by
  obtain ⟨f,h,rfl⟩ := C.repr x
  obtain ⟨g,k,rfl⟩ := C.repr y
  change C.rate (C.val _ (h.add k)) = _
  rw [C.rate_val,C.rate_val,C.rate_val]
  exact Subtype.ext ((C.raw_eq (f:=deriv (f+g)) (g:=deriv f+deriv g)).mpr
    ((h.diff.and k.diff).mono fun _ e => (e.1.hasDerivAt.add e.2.hasDerivAt).deriv))

theorem rate_mul (x y : C.FieldAt) : C.rate (x*y) = x * C.rate y + y * C.rate x := by
  obtain ⟨f,h,rfl⟩ := C.repr x
  obtain ⟨g,k,rfl⟩ := C.repr y
  change C.rate (C.val _ (h.mul k)) = _
  rw [C.rate_val,C.rate_val,C.rate_val]
  apply Subtype.ext
  apply (C.raw_eq (f:=deriv (f*g)) (g:=fun t => f t*deriv g t+g t*deriv f t)).mpr
  filter_upwards [h.diff,k.diff] with t a b
  rw [(a.hasDerivAt.mul b.hasDerivAt).deriv,add_comm,mul_comm (deriv f t)]

def tick : Derivation ℤ C.FieldAt C.FieldAt :=
  let H : C.FieldAt →+ C.FieldAt :=
    { toFun := C.rate
      map_zero' := by
        apply Subtype.ext
        exact C.rate_at (C.good_const 0) (g:=fun _ => 0)
          (Eventually.of_forall fun t => hasDerivAt_const t 0)
      map_add' := C.rate_add }
  Derivation.mk' H.toIntLinearMap C.rate_mul

theorem tick_val (h : C.Good f) (d : ∀ᶠ t in C.atU, HasDerivAt f (g t) t) :
    ↑(C.tick (C.val f h)) = C.raw g := C.rate_at h d

theorem constants : Kills C.tick ℝ := fun a =>
  Subtype.ext (C.tick_val (C.good_const a) (g:=fun _ => 0)
    (Eventually.of_forall fun t => hasDerivAt_const t a))

end Tilt.Clock
