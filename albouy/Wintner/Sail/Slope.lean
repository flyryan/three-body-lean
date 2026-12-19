module

public import Sail.Geometry

@[expose] public section
noncomputable section
namespace Sail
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def changes (m : ι → ℝ) (u : Row ι ℝ) (Z : ι → ℝ) :=
  ∃ o i j,area o i j Z (sheet (grav m u) Z)≠0

def swing (m : ι → ℝ) (u b : Row ι ℝ) :=
  ∃ z : V ℝ,z≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ z=0) ∧ changes m u (angle b z)

/-- The offset is read from ordinary differences. A common translation is immaterial. -/
def test (m : ι → ℝ) (u : Row ι ℝ) (q : ℝ → Row ι ℝ) :=
  ∃ (z : V ℝ) (Z : ι → ℝ), z≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ z=0) ∧
    (∀ i j,Tendsto (fun t=>(q t i-q t j) ⬝ᵥ z) atTop (𝓝 (Z i-Z j))) ∧ changes m u Z

lemma changes.scale (e : changes m u X)
    (f : ∀ i j,Y i-Y j=r*(X i-X j)) (w : r≠0) : changes m u Y := by
  obtain ⟨o,i,j,a⟩ := e
  have g : sheet (grav m u) Y=r • sheet (grav m u) X := by
    funext i
    simp only [sheet,f,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _=>by ring
  refine ⟨o,i,j,?_⟩
  have k := mul_ne_zero (pow_ne_zero 2 w) a
  rw [g]
  convert k using 1
  simp only [area,f,Pi.smul_apply,smul_eq_mul]
  ring

lemma limiting (l : Gives m q u b) (e : ∀ i j,(u i-u j) ⬝ᵥ z=0) (i j : ι) :
    Tendsto (fun t=>(q t i-q t j) ⬝ᵥ z) atTop (𝓝 (angle b z i-angle b z j)) := by
  have w (a : ι) : u a ⬝ᵥ z=u j ⬝ᵥ z :=
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (e a j))
  simpa only [height,sub_sub_sub_cancel_right,sub_dotProduct,angle] using
    (l.normal_limit w i).sub (l.normal_limit w j)

lemma alternative (l : Gives m q u b) : test m u q ↔ swing m u b := by
  constructor
  · rintro ⟨z,Z,w,e,t,k⟩
    exact ⟨z,w,e,k.scale (r:=1) (fun i j=>(tendsto_nhds_unique (limiting l e i j) (t i j)).trans (one_mul _).symm) one_ne_zero⟩
  rintro ⟨z,w,e,k⟩
  exact ⟨z,_,w,e,limiting l e,k⟩

lemma select (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (v : ¬Straight u) (e : swing m u b) :
    ∃ x y z, coordinates x y z ∧ (∀ i j,(u i-u j) ⬝ᵥ z=0) ∧ aligned u b y z ∧
      ∃ o i j,area o i j (angle u y) (angle (force m u) y)≠0 := by
  obtain ⟨z,d,f,k⟩ := e
  obtain ⟨o,i,j,a⟩ := k
  obtain ⟨w,r,c⟩ := read_offset s l h o v d f
  have g : w≠0 := by
    rintro rfl
    apply a
    rw [area,r i o,r j o]
    simp only [angle,dotProduct_zero,sub_zero,zero_mul]
  have u₀ := (inv_pos.mpr (len_pos g)).ne'
  have y : changes m u (angle u (Tilt.unit w)) :=
    changes.scale ⟨o,i,j,a⟩ (fun i j=>by
      rw [r i j]
      simp only [angle,Tilt.unit,dotProduct_smul,smul_eq_mul,mul_sub]) u₀
  rw [changes,sheet_grav] at y
  have a : Tilt.unit z ⬝ᵥ Tilt.unit w=0 := by
    simp only [Tilt.unit,dotProduct_smul,smul_dotProduct,c,smul_zero]
  exact ⟨_,_,_,axes (unit_one d) (unit_one g) a (mul_ne_zero u₀ (len_pos d).ne'),
    fun i j=>by simp [Tilt.unit,dotProduct_smul,f],fun i j=>by
      rw [mul_smul,show len z • Tilt.unit z=z by
        rw [Tilt.unit,smul_smul,mul_inv_cancel₀ (len_pos d).ne',one_smul]]
      simp only [angle,Tilt.unit,dotProduct_smul,smul_eq_mul,←mul_sub]
      exact congrArg _ (r i j),y⟩

end Sail
