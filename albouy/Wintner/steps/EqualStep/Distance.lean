module

public import EqualStep.Agrees

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four Tilt
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {s : Site} {X : List ℝ} {x y z : Wire} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}
  {n m k : ℕ} {i j : Label} {f g : Jet} {b c : ps} {q : Rows}

noncomputable section

def Q (w : ℝ) (P L N : Label→ps) (i j : Label) :=
  pc (1/|idx j-idx i|^2)*metric w P L N i j
def H (J : Label→Label→ps) (i j : Label) := pc (|idx j-idx i|^3)*J i j

variable (a₀ : Script r a β δ t p w J P L N) (d₀ : Given s X d r a β δ t p w)
include a₀

lemma metric_zero (i j : Label) : cf 0 (metric w P L N i j)=(idx j-idx i)^2 := by
  have e (x y : ps) : cf 0 (x*y)=cf 0 x*cf 0 y := by
    rw [Strait.convolve]
    simp
  simp only [metric,sq,map_add,e,
    map_sub,a₀.first.start,a₀.second.start,a₀.third.start,sub_zero,mul_zero,add_zero]

lemma Q_zero (e : i≠j) : cf 0 (Q w P L N i j)=1 := by
  rw [Q,PowerSeries.coeff_C_mul,metric_zero a₀,sq_abs]
  exact one_div_mul_cancel (pow_ne_zero 2 (idx_ne e))

lemma H_zero (e : i≠j) : cf 0 (H J i j)=1 := by
  rw [H,PowerSeries.coeff_C_mul,a₀.start,inv_pow,mul_inv_cancel₀
    (pow_ne_zero 3 (abs_ne_zero.mpr (idx_ne e)))]

lemma Q_cube (e : i≠j) : Q w P L N i j ^ 3 * H J i j ^ 2=1 := by
  have eq : (1/|idx j-idx i|^2)^3*(|idx j-idx i|^3)^2=1 := by
    field_simp [idx_ne e]
  rw [Q,H,mul_pow,mul_pow,mul_mul_mul_comm,←map_pow,←map_pow,←map_mul,eq,map_one,
    one_mul,mul_comm,a₀.law _ _ e]

omit a₀
include d₀

lemma metric_agrees (a : MatrixAt s X n q P L N) (i j : Label) :
    Agrees s X n (metricRow s d q i j) (Q w P L N i j) := by
  intro k hk
  have t := (((a.fst.square i j k hk).add (a.snd.square i j k hk)).add
    (d₀.norm.multiply (a.thd.square i j k hk))).fraction 1 (width j i ^ 2)
  simp only [Q,metric,metricRow,PowerSeries.coeff_C_mul,map_add]
  simpa only [Int.cast_one,Nat.cast_pow,width_eq] using t

end
end EqualStep.Pack
