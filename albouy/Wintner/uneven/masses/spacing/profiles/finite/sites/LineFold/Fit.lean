module

public import LineRecast.Check

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


/-- A necessary condition in every scale, before reduction. The moment
table used for the second and third coordinates after changing basis
includes the divisors d and dP. -/
def sheet (s : Start ℝ) (p d q : ℝ) :=
  s.bench 1 p d q (fun i=>q*d^(i-1)*s.raw i 0 .third/s.P)

structure FitsAll (s : Start ℝ) : Prop where
  active : s.P≠0
  change : ∀ d : ℝ,d≠0 → ∃ p : ℝ, 2*p*s.P+d*s.K=0 ∧
    p*s.pivot Int.cast=d*s.numerator Int.cast ∧
    ∀ q : ℝ,q≠0 → Rules Int.cast (sheet s p d q)

def same : Link ℝ ℝ := ⟨Eq,rfl,congrArg₂ (·+·),congrArg₂ (·-·),congrArg₂ (·*·)⟩

lemma Rules_shift {a b : Bench ℝ} (w : Along same a b) (h : Rules Int.cast a) :
    Rules Int.cast b := by
  have k:=w.check1 (C:=Int.cast) (D:=Int.cast) (fun _=>rfl) false
  have j:=w.check2 (C:=Int.cast) (D:=Int.cast) (fun _=>rfl)
  exact ⟨Eq.trans (Eq.symm k) h.1,Eq.trans (Eq.symm j) h.2⟩

namespace FitsAll
variable {s : Start ℝ} (h : FitsAll s)
include h

lemma ordinary : s.check Int.cast (1/2) := by
  have z:=h.active
  obtain ⟨p,x,y,q⟩:=h.change s.P z
  have p0 : p=0-s.K*(1/2) := by
    apply mul_right_cancel₀ z
    linear_combination x/2
  refine ⟨?_,Rules_shift ?_ (q 1 one_ne_zero)⟩
  · unfold Start.sixth
    rw [Int.cast_ofNat]
    rw [p0] at y
    linear_combination -2*y
  refine ⟨Int.cast_one.symm,rfl,fun _ _ _=>rfl,p0,rfl,Int.cast_one.symm,fun i hi=>?_⟩
  change 1*s.P^(i-1)*s.raw i 0 .third/s.P=
    repeatMul (Int.cast 1) s.P (i-2)*s.raw i 0 .third
  rw [Int.cast_one,times_eq,show i-1=i-2+1 by omega,pow_succ]
  field_simp

lemma alternate (v : s.pivot Int.cast≠0) :
    2*(tilt s)*s.P+s.K=0 ∧ ∀ q:ℝ,q≠0 → Rules Int.cast (sheet s (tilt s) 1 q) := by
  obtain ⟨p,x,y,q⟩:=h.change 1 one_ne_zero
  rw [one_mul] at x y
  rw [show tilt s=p from (eq_div_iff v |>.mpr y).symm]
  exact ⟨x,q⟩

lemma remote_eq (v : s.pivot Int.cast≠0) : Rules Int.cast (remote s) := by
  refine Rules_shift ?_ ((h.alternate v).2 s.P h.active)
  refine ⟨rfl,rfl,fun _ _ _=>rfl,rfl,rfl,rfl,fun i _=>?_⟩
  change s.P*1^(i-1)*s.raw i 0 .third/s.P=s.raw i 0 .third
  rw [one_pow,mul_one,mul_div_cancel_left₀ _ h.active]

end FitsAll

end

end LineFold
