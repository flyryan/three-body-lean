module

public import Four.Decode

/-! The first- and second-derivative formulas for a scaled orthonormal pair. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] {D : Derivation ℤ F F} {e f n : V F}
    {r a b c : F}

structure Rates (D : Derivation ℤ F F) (e f n : V F) (a b c : F) : Prop where
  frame : Ortho e f n
  de : diffV D e = a • f + b • n
  df : diffV D f = (-a) • e + c • n
  dn : diffV D n = (-b) • e + (-c) • f

theorem get_rates [CharZero F] (D : Derivation ℤ F F) (t : Ortho e f n) :
    ∃ a b c, Rates D e f n a b c := by
  refine ⟨diffV D e ⬝ᵥ f,diffV D e ⬝ᵥ n,diffV D f ⬝ᵥ n,t,?_,?_,?_⟩
  · have h := t.resolve (diffV D e)
    rwa [diffUnit D _ t.en,zero_smul,zero_add] at h
  · have h := t.resolve (diffV D f)
    rwa [diffUnit D _ t.fn,zero_smul,add_zero,diffOrth D _ _ t.fe,dotProduct_comm f] at h
  · have h := t.resolve (diffV D n)
    rwa [diffUnit D _ t.nn,zero_smul,add_zero,diffOrth D _ _ t.ne,diffOrth D _ _ t.nf,
      dotProduct_comm n (diffV D e),dotProduct_comm n (diffV D f)] at h

def diag (D : Derivation ℤ F F) (r a b : F) := r^2 * D (D r) - r^3*(a^2+b^2)
def side (D : Derivation ℤ F F) (r a b c : F) := r^2 * (2*D r*a + r*(D a-b*c))
def lift (D : Derivation ℤ F F) (r a b c : F) := 2*D r*b + r*(D b+a*c)

theorem column (r : F) (p : diffV D e = a • f + b • n)
    (q : diffV D f = (-a) • e + c • n) (u : diffV D n = (-b) • e + (-c) • f) :
    two D r e = diag D r a b • e + side D r a b c • f + (r^2 * lift D r a b c) • n := by
  simp only [two,dd,diffV_mul,p,diffV_add,q,u,diag,side,lift]
  module

namespace Rates
variable (s : Rates D e f n a b c)
include s

theorem left (r : F) :
    two D r e = diag D r a b • e + side D r a b c • f + (r^2 * lift D r a b c) • n :=
  column r s.de s.df s.dn

theorem right (r : F) :
    two D r f = diag D r (-a) c • f + side D r (-a) c b • e +
      (r^2 * lift D r (-a) c b) • n :=
  column r s.df (by rw [neg_neg];exact s.de) (s.dn.trans (add_comm _ _))

end Rates
end Four
