module

public import Ridge.Normal

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

lemma transport (p : ∀ i,0<m i) (w : ∀ i j,X i-X j=r*(Y i-Y j)) (i : ι) :
    level m X i = r*level m Y i := by
  have t : (∑ j,m j)≠0 :=
    (sum_pos (fun j _ => p j) ⟨i,mem_univ _⟩).ne'
  have e : (∑ j,m j) * level m X i - ∑ j,m j*level m X j =
      r*((∑ j,m j) * level m Y i - ∑ j,m j*level m Y j) := by
    rw [sum_mul,sum_mul,←sum_sub_distrib,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [←mul_sub,←mul_sub,diff,diff,w]
    ring
  rw [at_mean p X i,at_mean p Y i,sub_zero,sub_zero,mul_left_comm] at e
  exact mul_left_cancel₀ t e

lemma present (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (w : breakUp m u)
    (a : z≠0) (n : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (y' : ∀ i,level m (angle b z) i≠0) :
    ∃ x y z k,Oriented m u b x y z k ∧ ∀ i,tall m u y i≠0 := by
  obtain ⟨σ,_⟩ := id w
  have r := read_offset s l e (σ 0) w.not_line a n
  obtain ⟨u₀,t,g⟩ := r
  have c : u₀≠0 := by
    intro zero
    exact y' (σ 0) (transport (Y:=angle u u₀) s.run.mass (r:=0)
      (fun i j => by rw [zero_mul];simpa [angle,zero] using t i j) (σ 0) |>.trans (zero_mul _))
  let y := Tilt.unit u₀
  have j : (len u₀)⁻¹≠0 := (inv_pos.mpr (len_pos c)).ne'
  have o : ∀ i,tall m u y i≠0 := by
    intro i
    have r (i j : ι) : angle u y i-angle u y j=(len u₀)⁻¹*(angle b z i-angle b z j) := by
      rw [t i j]
      simp only [y,angle,Tilt.unit,dotProduct_smul,smul_eq_mul,mul_sub]
    exact (transport s.run.mass r i).trans_ne (mul_ne_zero j (y' i))
  have orth : Tilt.unit z ⬝ᵥ y=0 := by
    simp only [y,Tilt.unit,dotProduct_smul,smul_dotProduct,g,smul_zero]
  have f := axes (unit_one a) (unit_one c) orth (mul_ne_zero j (len_pos a).ne')
  have m' : ((len u₀)⁻¹*len z) • Tilt.unit z=(len u₀)⁻¹ • z := by
    rw [mul_smul,Tilt.unit,smul_smul (len z),mul_inv_cancel₀ (len_pos a).ne',one_smul]
  rw [m'] at f
  obtain ⟨d,L⟩ := locate s l e w f (fun i j=>by simp [dotProduct_smul,n])
    (fun i j=>by
      simp only [angle,Tilt.unit,dotProduct_smul,smul_eq_mul,←mul_sub]
      exact congrArg _ (t i j))
  exact ⟨_,_,_,_,L,o⟩

end Ridge
