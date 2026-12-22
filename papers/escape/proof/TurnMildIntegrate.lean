import TurnMildQuadratic

/-! Recover a bounded correction from its derivative without a series hypothesis. -/
namespace Three.TurnMild
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero TurnRoots TurnLeading
variable {W : E} {i j l o : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "Atz" => L z w b
local notation "tz" => spin (P.i T) (P.i S) z
variable (v : Near P D z w b e γ T S h)
  (g : Value P w a) (p : Value P (ratio (logD D z) w) 0) (k : Value P (L z w b) 16)
include v g p k


omit v g p k in
theorem integrate (u : Data P H z) {n : ℕ} (hn : n≠0) (f : Value P x a)
    (d : Value P (H x/z^n) c) :
    Value P ((x-P.i a)/z^n) (c/(n:K)) := by
  have r := f.sub (P.const a)
  rw [sub_self] at r
  have m : H (x-P.i a)=H x := by rw [u.law.sub,u.fixed,sub_zero]
  obtain ⟨i,s⟩:= TurnLeading.coefficient (n:=n) u r (by
    intro W q lo _ nW j t
    have k₁:=t.dot
    rw [m,mul_one] at k₁
    have l:=(d.mul j)
    rw [show H x/z^n*(z^n/W)=H x/W by field_simp [u.nz],mul_zero] at l
    exact lo.ne' (by exact_mod_cast k₁.unique l))
  have e₁:=s.dot
  rw [m] at e₁
  have f₁ : i=c/(n:K) := (eq_div_iff (by exact_mod_cast hn)).mpr
    ((mul_comm i (n:K)).trans (e₁.unique d))
  exact f₁ ▸ s.val

theorem size : Value P ((w-P.i a)/z^2) (e/16*a) := by
  have r:=integrate v.data (n:=2) (by decide) g (size_deriv v g p k)
  convert r using 1
  norm_num
  ring

end
end Three.TurnMild
