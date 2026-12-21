module

public import LineFold.Fit

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


/-- A divided difference of the pure moment evaluated on the mass
pencil. Its value at a double argument may be nonzero. -/
structure Secant (s b : Start ℝ) (e : ℝ) (q : ℕ→ℝ) : Prop where
  eq : ∀ i : ℕ, polar b s i=e*q i

variable {s b : Start ℝ} {e : ℝ} {q : ℕ→ℝ}

theorem compensate (h : FitsAll s) (v : s.pivot Int.cast≠0)
    (u : b.P≠0) (w : q 2≠0) (a : Secant s b e q) (i : ℕ) :
    s.raw i 0 .third/s.P=adjust b (tilt s) q i := by
  have p:=h.active
  have d:=(h.alternate v).1
  have y:=a.eq 2
  change b.P*s.K-s.P*b.K=e*q 2 at y
  have k : (-(tilt s + tilt s)*b.P-b.K)/q 2=e/s.P := by
    apply (div_eq_div_iff w p).2
    linear_combination y - b.P*d
  rw [adjust,k]
  have m:=a.eq i
  unfold polar at m
  field_simp
  linear_combination m

theorem near_eq (h : FitsAll s) (v : s.pivot Int.cast≠0)
    (u : b.P≠0) (w : q 2≠0) (a : Secant s b e q) :
    Rules Int.cast (near s b q) := by
  refine Rules_shift ?_ ((h.alternate v).2 1 one_ne_zero)
  refine ⟨rfl,rfl,fun _ _ _=>rfl,rfl,rfl,rfl,fun i _=>?_⟩
  change 1*1^(i-1)*s.raw i 0 .third/s.P=adjust b (tilt s) q i
  rw [one_pow,one_mul,one_mul]
  exact compensate h v u w a i

end

end LineFold
