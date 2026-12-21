module

public import LineBasis.Reduce

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {a p w s c : ℝ} {J : Label→Label→ps} {P : Slot→Label→ps}

def res (d : ℝ) (L : Label → ps) := fun i=>pc d*L i

lemma pull_res (m : Label→ℝ) (j : Label→Label→ps) (L : Label→ps) (d : ℝ) (i : Label) :
    EqualStep.pull m j (res d L) i=pc d*EqualStep.pull m j L i := by
  simp only [EqualStep.pull,res,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

lemma table_res {m : Label→ℝ} {j : Label→Label→ps} {L : Label→ps}
    {t : ℝ} {u v : Label→ℝ} {o : Label}
    (h : EqualStep.Table m o t j u v L) (d : ℝ) :
    EqualStep.Table m o t j (d • u) (d • v) (res d L) := by
  refine ⟨fun i=>?_,fun i=>?_,fun i n k=>?_⟩
  · simp only [res,PowerSeries.coeff_C_mul,h.start,Pi.smul_apply,smul_eq_mul]
  · simp only [res,PowerSeries.coeff_C_mul,h.offset,Pi.smul_apply,smul_eq_mul]
  rw [pull_res,pull_res,←mul_sub]
  simp only [res,PowerSeries.coeff_C_mul]
  linear_combination d*h.impulse i n k

lemma bracket_res (P L N : Label→ps) (d : ℝ) :
    LineGuard.bracket P (res d L) N=pc d*LineGuard.bracket P L N := by
  simp only [LineGuard.bracket_eq,res]
  ring

lemma dist_res (P L N : Label→ps) {d : ℝ} (hd : 4*d^2=1) (i j : Label) :
    dist w 4 (triple P (res d L) N) i j=EqualStep.metric w P L N i j := by
  have b : pc 4 * (pc d)^2=1:= by rw [←map_pow,←map_mul,hd,map_one]
  simp only [dist,triple,res,EqualStep.metric,←mul_sub,mul_pow,←mul_assoc,b,one_mul]

end Axes

end LineBasis
