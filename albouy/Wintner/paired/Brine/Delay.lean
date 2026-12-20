module

public import Brine.Integrate

@[expose] public section
noncomputable section
namespace Brine
open Set Filter Topology Polynomial Horizon Finset
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {n k l m : ℕ} {a b c : ℝ} {f g h : ℝ → ℝ} {p q : Deck}
variable {A B C₀ : ps}
lemma Read.shift (q : All f) : Read (fun t=>f t/t) 0 := by
  intro n
  obtain ⟨p,k,v⟩:=q n
  have d:=Nat.le_succ n
  refine ⟨_,k.shift.down d,fun i t=>v.slide i (t.trans d),fun i h=>?_⟩
  rw [map_zero]
  cases i with
  | zero=>simp [shiftOp]
  | succ i=>
    have e:=v (3*i+2) (by omega)
    rw [show 3*(i+1)=3*i+2+1 by omega]
    exact coeff_eq_zero_of_natDegree_lt (by simp only [shiftOp];omega)

lemma log_read : Read (fun t=>Real.log t/t^3) px := by
  intro n
  let p : Deck := fun i=>if i=3 then X else 0
  have b : Bound p (n+3) := by
    intro i _
    dsimp [p]
    split <;> simp_all
  have u : Fits (fun t=>Real.log t/t^3) p (n+3) := by
    have e (t : ℝ) : cut p (n+3) t = Real.log t / t^3 := by
      rw [cut,sum_eq_single_of_mem 3 (by simp)]
      · simp [p]
      · intro i _ z
        simp [p,z]
    exact ⟨fun i l=>by have := b i l;omega,by simp [Tiny,e]⟩
  refine ⟨_,u.down (by omega),fun i l=>b i (by omega),fun i l=>?_⟩
  by_cases j : i=1
  · subst i
    simp [p]
  have e : 3*i≠3 := by omega
  simp [p,e,PowerSeries.coeff_X,j]

lemma Track.delay (x : Track n f) : Track (n+3) (fun t=>f t/t^3) := by
  refine x.shift.shift.shift.congr (Eventually.of_forall fun t=>?_)
  simp only [div_eq_mul_inv,←inv_pow]
  ring

lemma Track.slow (x : Track n h) (e : 0<n) (z : Tendsto h atTop (𝓝 a))
    (d : ∀ᶠ t in atTop,HasDerivAt g (h t/t) t) : Track (n+3) (fun t=>g t/t^3) := by
  refine ((x.detrend e z d).delay.add ((track_const _ a).mul (log_read.all _))).congr ?_
  exact Eventually.of_forall fun t=>by simp only [sub_div,mul_div_assoc,sub_add_cancel]

lemma All.slow (x : All h) (z : Tendsto h atTop (𝓝 a))
    (d : ∀ᶠ t in atTop,HasDerivAt g (h t/t) t) :
    Read (fun t=>g t/t^3) (pc a*px) := by
  have y : All (fun t=>g t-a*Real.log t) :=
    fun n=>((x (n+1)).detrend (Nat.succ_pos _) z d).down (Nat.le_succ _)
  have m := Read.shift (f:=fun t=>(g t-a*Real.log t)/t/t)
    (fun n=>((y n).shift.shift).down (by omega))
  rw [←zero_add (pc a*px)]
  refine (m.add ((fixed a).mul log_read)).congr (Eventually.of_forall fun t=>?_)
  simp only [div_eq_mul_inv,←inv_pow]
  ring

end Brine
