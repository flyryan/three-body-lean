import LineWallRead
import LineWallGeneral

/-! A rational differential equation and a polynomial identity give a local coefficient restriction. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

def den (W L : E) := 2*W^4*L
def num (W p q L v : E) :=
  den W L * (3*v-2*L) + W^2*p*(v-L) + W*q*L - p^2

theorem cleared.second (h : cleared H W p q L) :
    den W L * H (H L) = num W p q L (H L) := by
  unfold num den
  unfold cleared at h
  linear_combination h

theorem At.leading (l : At P H z) (i : (L-α)/z ∈ P.S)
    (c : Value P α a) : Value P L a := by
  have g : Value P (L-α) 0 := by
    apply Value.small.mpr
    obtain ⟨s,j,k⟩ := Value.small.mp l.vanish
    refine ⟨s*((L-α)/z),P.S.mul_mem j i,?_⟩
    rw [← mul_assoc,←k,mul_div_cancel₀ _ l.nz]
  simpa only [sub_add_cancel,zero_add] using g.add c

theorem At.oper [CharZero K] (l : At P H z)
    {J A B R : E → E → E → E} (o : cleared H W p q L)
    (i : (L-α)/z ∈ P.S) (u : H L/z ∈ P.S)
    (w : Value P W 1) (g : Value P α a) (h : a ≠ 0)
    (der : H (J z (L-α) (H L)) - (k:E)*J z (L-α) (H L) - x =
      A z (L-α) (H L) + B z (L-α) (H L)*H (H L))
    (alg : ∀ r v, den W (α+z*r)*A z (z*r) (z*v) +
        num W p q (α+z*r) (z*v)*B z (z*r) (z*v) = z^(k+1)*R z r v)
    (reg : ∀ r v, r ∈ P.S → v ∈ P.S → R z r v ∈ P.S) :
    Silent P H (x/z^k) := by
  have t : Value P 2 2 := by simpa only [one_add_one_eq_two] using P.one.add P.one
  have y : Value P (den W L) (2*1^4*a) := (t.mul (w.pow 4)).mul (l.leading i g)
  refine l.order (y:=J z (L-α) (H L)) y (by simpa using h) (reg _ _ i u) ?_
  have m := alg ((L-α)/z) (H L/z)
  rw [mul_div_cancel₀ _ l.nz,mul_div_cancel₀ _ l.nz,add_sub_cancel] at m
  rw [der,mul_add,←m]
  congr 1
  rw [←o.second]
  ring

theorem power (d : Law H) (p : E) (n : ℕ) :
    H (p^n)=(n:E)*p^(n-1)*H p := by
  cases n with
  | zero => simp [d.one]
  | succ n => simpa only [Nat.succ_sub_one,Nat.cast_succ] using powerD d p n

end
end Three.LineWall
