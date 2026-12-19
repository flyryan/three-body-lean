module

public import Horizon.Tension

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

open scoped Classical
variable {m : Label → ℝ} {u b : Row Label ℝ} {n x y z : V ℝ}
  {A B : Kernel ℝ} {i j : Label} {g : Profile} {c k : ℝ}

lemma row_less (u v : Row Label ℝ) (x : V ℝ) : row (u-v) x=row u x-row v x := by
  ext i
  simp only [row_entry',Pi.sub_apply,sub_dotProduct]
  ring

lemma pivot_link (o : Ortho y x n) (f : row b x=c • row u y) (h : row b y=0)
    (v : row b n=0) (a : Row Label ℝ) (i j : Label) :
    pivot a b i j=c * jump (row a x) i j * jump (row u y) i j := by
  have z : pairs b i j ⬝ᵥ x=c*jump (row u y) i j := by
    rw [←jump_smul,←f,jump_row];rfl
  rw [pivot,dotProduct_comm,polar o (pairs b i j) (pairs a i j) (row_iff.mp v j i),z,jump_row a,
    show pairs b i j ⬝ᵥ y=0 from row_iff.mp h j i,zero_mul,add_zero,pairs]
  ring

def steep (g : Profile) : ps := invr g^5
def angle (g : Profile) : ps := first g * invr g^7

def peak (m : Label → ℝ) (u : Row Label ℝ) (A B : Kernel ℝ) : Kernel ps :=
  tune m u A steep - px • tune m u B steep
def peakRate (m : Label → ℝ) (u : Row Label ℝ) (A B : Kernel ℝ) : Kernel ps :=
  tune m u A steep - (5:ps) • (tune m u A angle - px • tune m u B angle)

lemma scaled_profile (m : Label → ℝ) (o : Ortho y x n)
    (f : row b x=c • row u y) (h : row b y=0) (v : row b n=0) :
    let D := tension m u (row u x) (row u y)
    let E := tension m u (row (force m u) x) (row u y)
    surge m u b=(-3*pc c) • peak m u D E ∧
      surgeRate m u b=(-3*pc c) • peakRate m u D E := by
  dsimp only
  constructor <;> funext i j <;>
    simp only [surge,surgeRate,peak,peakRate,tune,lever,pivot_link o f h v,tension,steep,angle,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul] <;> ring

end Horizon
