module

public import LineBuild.Model

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} [Fintype I] {K : Type} [Field K] [CharZero K]
  {d : Table I K} {y z : Flight I K} {r w : K} {p : LineScale.Params K}

lemma generated (b : Bank K) (a : Base d y r w) : step b d r w y=y := by
  have u : advance b d y (axis K) (rest K) y.u=y.u :=
    (advance_iff b y).mpr ⟨⟨a.ux,a.uy,a.uz⟩,a.du⟩
  have m : advance b d y (rest K) (side K) y.m=y.m :=
    (advance_iff b y).mpr ⟨⟨a.mx,a.my,a.mz⟩,a.dm⟩
  have v : advance b d y (rest K) (axis K) y.z=y.z :=
    (advance_iff b y).mpr ⟨⟨a.zx,a.zy,a.zz⟩,a.dz⟩
  have l : advanceBody b d y=y := by
    rw [advanceBody,u,m,v]
  have f (i : I) : inverse b (rad d y r w i) = y.f i := by
    have e:=start_radius a.toStart d r w i
    have z:=cubic b e (rec_zero b _) (inverse_eq b e)
    apply PowerSeries.ext
    intro n
    exact (Agree.same (n:=n) _).invert e e (rec_zero b _) (a.f i) z (a.rule i) n le_rfl
  rw [step,l]
  simp only [f]

theorem only (a : Base d y r w) (e : Base d z r w) : y=z :=
  (contract (Bank.ground K) d r w).only (generated _ a) (generated _ e)

theorem attained (a : Base d y r w) :
    move (PowerSeries.map (evaluate r w)) (universal d)=y :=
  only ((built d).realize r w) a

theorem same_row (a : Base d y r w) (i : ℕ) :
    evaluate r w (determinant (universal d) i)=coeff i (vol y) := by
  have g:=congrArg (coeff i) (up_volume (still (evaluate r w)) (universal d))
  rw [Pair.up_coeff] at g
  change evaluate r w (determinant (universal d) i)=
    coeff i (vol (move (PowerSeries.map (evaluate r w)) (universal d))) at g
  rwa [attained a] at g

theorem required (a : Base d y r w) (i : I) (h : Data p d)
    (e : r≠0) (v : vol y=0) (n : ℕ) :
    evaluate r w (test (universal d) n)=0 := by
  have t:=same_row a n
  rw [←(built d).factor i h n,map_mul,map_width,v,map_zero] at t
  exact (mul_eq_zero.mp t).resolve_left e

#print axioms only
#print axioms required

end

end LineBuild
