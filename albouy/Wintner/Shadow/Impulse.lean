module

public import Shadow.Edges

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}


def board (d e : ι→ι→ps) : ι→ι→dp := fun i j=>dual (d i j) (e i j)
def Joint (x y : ℝ→ι→ι→ℝ) (a : ι→ι→dp) :=
  ∀ i j,Twin (fun t=>x t i j) (fun t=>y t i j) (a i j)

def bias (m : ι → ℝ) (u : Row ι ℝ) (i j : ι) :=
  m j * (len (pairs u i j))⁻¹^5

def pivot (u d : Row ι ℝ) (i j : ι) : ℝ := pairs u i j ⬝ᵥ pairs d i j
def lever (m : ι → ℝ) (u d : Row ι ℝ) (i j : ι) : ps :=
  pc (pivot u d i j) - px * pc (pivot (force m u) d i j)

def surge (m : ι → ℝ) (u d : Row ι ℝ) : ι→ι→ps :=
  fun i j => -3 * pc (bias m u i j)*lever m u d i j*invr (chart m u i j)^5
def surgeRate (m : ι → ℝ) (u d : Row ι ℝ) : ι→ι→ps :=
  fun i j => -3 * pc (bias m u i j)*(pc (pivot u d i j)*invr (chart m u i j)^5 -
    5*first (chart m u i j)*lever m u d i j*invr (chart m u i j)^7)

omit [Fintype ι] in
lemma pivot_dot (u : Row ι ℝ) (i j : ι) :
    constV (pairs u i j) ⬝ᵥ constV (pairs b i j-pairs b' i j)=pc (pivot u (b-b') i j) := by
  rw [const_dot,pivot]
  congr 2
  simp only [pairs,Pi.sub_apply]
  abel

lemma lever_dot (m : ι → ℝ) (u : Row ι ℝ) (i j : ι) :
    ribbon (pairs u i j) (pairs (force m u) i j) ⬝ᵥ constV (pairs b i j-pairs b' i j)=
      lever m u (b-b') i j := by
  rw [ribbon,sub_dotProduct,smul_dotProduct,smul_eq_mul,pivot_dot,pivot_dot,lever]

lemma Duo.surge_pair (d : Duo m I q v q' v' u b b') :
    Joint (fun t=>grav m (atScale q t)) (fun t=>grav m (atScale q' t))
      (board (predicted m u) (surge m u (b-b'))) := by
  intro i j
  have e := d.pair_inv i j
  dsimp only at e
  refine ((Twin.same (head_const (m j))).mul (e.pow 3)).pair (Sail.predict d.first i j) ?_
  rw [DualNumber.snd_mul,snd_pow,lever_dot]
  simp only [surge,bias,map_mul,map_pow,smul_eq_mul,nsmul_eq_mul,primal,tangent_part,
    zero_mul,add_zero]
  norm_num
  ring

end Shadow
