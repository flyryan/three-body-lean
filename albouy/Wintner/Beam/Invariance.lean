module

public import Beam.Chart

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

local notation "arrow" => Chords.arrow

lemma scaled_len (c : ℝ) (x : V ℝ) : len (c • x)=|c| * len x := by
  simp only [len,root_real,smul_dotProduct,dotProduct_smul,smul_eq_mul,←mul_assoc,←sq]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

lemma scaled_arrow (c : ℝ) (v x : V ℝ) (h : x ⬝ᵥ x=1) (a : ℝ) :
    (a*(len (c • v))⁻¹^3) • (c • v)=
      (a*(len (c • x))⁻¹^3*c) • arrow v := by
  have e : len x=1 := by rw [len,root_real,h,Real.sqrt_one]
  simp only [Chords.arrow,scaled_len,e,mul_one,mul_inv_rev,smul_smul]
  congr 1
  ring

lemma formula (n : Net m u L x) (h : L.res W=0) :
    ∃ f : ℝ → V ℝ,∀ i, force m W i =
      ∑ d∈slopes (rel (angle u x) (angle (force m u) x)),
        group m u (rel (angle u x) (angle (force m u) x)) d (angle u x) i • f d := by
  obtain ⟨P,Q,e⟩ := n.rows h
  let k := rel (angle u x) (angle (force m u) x)
  refine ⟨fun d => arrow (P+d • Q),fun i=>?_⟩
  simp only [force,group,Finset.sum_smul]
  rw [Finset.sum_comm (s:=slopes k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem _ (mem k i j)]
  · have l : W j-W i=(angle u x j-angle u x i) • (P+k i j • Q) := by
      rw [e,quotient (A:=angle (force m u) x) (n.line.inject n.apart) i j,smul_add,smul_smul,mul_comm]
    rw [ite_eq_left rfl]
    simp only [interaction,l,n.line j i]
    exact scaled_arrow _ _ _ n.unit _
  intro d _ a
  simp [show rel (angle u x) (angle (force m u) x) i j≠d from Ne.symm a]

lemma Net.invariant (n : Net m u L x) (h : L.res W=0) : L.res (force m W)=0 := by
  obtain ⟨f,p⟩ := formula n h
  rw [L.by_column]
  intro i
  simp only [p,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Grid.collection n.edges (fun d => f d i)

end Beam
