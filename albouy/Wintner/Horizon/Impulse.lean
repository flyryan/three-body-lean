module

public import Horizon.EdgePair

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {m : Label → ℝ} {I : Set ℝ} {q v q' v' : ℝ → Row Label ℝ}
  {u b b' : Row Label ℝ} {n x y : V ℝ} {i j : Label}

lemma Twin.pair {f g : ℝ → ℝ} {a : dp} {p d : ps} (b : Twin f g a)
    (h : Head f p) (k : a.snd=d) : Twin f g (dual p d) := by
  rw [←b.left.unique h,←k]
  exact b

def bias (m : Label → ℝ) (u : Row Label ℝ) (i j : Label) :=
  m j * (len (pairs u i j))⁻¹^5

def pivot (u d : Row Label ℝ) (i j : Label) : ℝ := pairs u i j ⬝ᵥ pairs d i j
def lever (m : Label → ℝ) (u d : Row Label ℝ) (i j : Label) : ps :=
  pc (pivot u d i j) - px * pc (pivot (force m u) d i j)

def surge (m : Label → ℝ) (u d : Row Label ℝ) : Kernel ps :=
  fun i j => -3 * pc (bias m u i j)*lever m u d i j*invr (chart m u i j)^5
def surgeRate (m : Label → ℝ) (u d : Row Label ℝ) : Kernel ps :=
  fun i j => -3 * pc (bias m u i j)*(pc (pivot u d i j)*invr (chart m u i j)^5 -
    5*first (chart m u i j)*lever m u d i j*invr (chart m u i j)^7)

lemma pivot_dot (u : Row Label ℝ) (i j : Label) :
    constV (pairs u i j) ⬝ᵥ constV (pairs b i j-pairs b' i j)=pc (pivot u (b-b') i j) := by
  rw [const_dot,pivot]
  congr 2
  simp only [pairs,Pi.sub_apply]
  abel

lemma lever_dot (m : Label → ℝ) (u : Row Label ℝ) (i j : Label) :
    ribbon (pairs u i j) (pairs (force m u) i j) ⬝ᵥ constV (pairs b i j-pairs b' i j)=
      lever m u (b-b') i j := by
  rw [ribbon,sub_dotProduct,smul_dotProduct,smul_eq_mul,pivot_dot,pivot_dot,lever]

lemma Duo.surge_pair (d : Duo m I q v q' v' u b b') :
    PairK (fun t=>grav m (atScale q t)) (fun t=>grav m (atScale q' t))
      (twinK (predicted m u) (surge m u (b-b'))) := by
  intro i j
  have e := d.pair_inv i j
  dsimp only at e
  refine ((Twin.same (head_const (m j))).mul (e.pow 3)).pair (d.first.predict i j) ?_
  rw [DualNumber.snd_mul,snd_pow,lever_dot]
  simp only [surge,bias,map_mul,map_pow,smul_eq_mul,nsmul_eq_mul,primal,tangent_part,
    zero_mul,add_zero]
  norm_num
  ring

end Horizon
