module

public import Beam.Persist
public import Tilt.Line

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

def Straight (u : Row ι ℝ) : Prop :=
  ∃ e : V ℝ,e≠0 ∧ ∀ i j,∃ κ : ℝ,u i-u j=κ • e

lemma normalized (a : x≠0) :
    ((len x)⁻¹ • x) ⬝ᵥ ((len x)⁻¹ • x)=1 := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←len_sq]
  field_simp [(len_pos a).ne']

omit [Fintype ι] in
lemma Straight.choose (h : Straight u) : ∃ x y z,Line x u ∧ Ortho x y z := by
  obtain ⟨w,d,f⟩ := h
  let x := (len w)⁻¹ • w
  have a : x ⬝ᵥ x=1 := normalized d
  obtain ⟨r,b,e⟩ := Tilt.normal_one x
  let y := (len r)⁻¹ • r
  have c : y ⬝ᵥ y=1 := normalized b
  have k : x ⬝ᵥ y=0 := by simp only [y,dotProduct_smul,e,smul_zero]
  refine ⟨x,y,x ⨯₃ y,?_,a,c,?_,k,dot_normal _ _,dot_normal' _ _,?_⟩
  · intro i j
    obtain ⟨t,z⟩ := f i j
    have g : u i-u j=(t*len w) • x := by
      rw [z,mul_smul,show len w • x=w from smul_inv_smul₀ (len_pos d).ne' _]
    rw [angle,angle,←sub_dotProduct,g,smul_dotProduct,a,smul_eq_mul,mul_one]
  · rw [cross_dot_cross,a,c,k,zero_mul,mul_one,sub_zero]
  rw [cross_cross_eq_smul_sub_smul,a,dotProduct_comm y x,k,one_smul,zero_smul,sub_zero]

lemma cross_section (s : Separate m I q v u) (l : Gives m q u b)
    (p : ¬Plane I q) (h : Line x u) (a : Ortho x y z) (o : ι) :
    ∃ i j,area o i j (angle b y) (angle b z)≠0 := by
  apply find_pivot
  intro c d w
  let n := c • y+d • z
  have zero : n=0 := by
    by_contra e
    apply p
    refine s.plane l o n e ?_ ?_
    · intro i j
      rw [h,smul_dotProduct]
      simp only [n,dotProduct_add,dotProduct_smul,a.ef,a.ez,smul_zero,zero_add]
    intro i j
    have f := w i
    have g := w j
    simp only [angle] at f g
    simp only [n,dotProduct_add,dotProduct_smul,sub_dotProduct,smul_eq_mul]
    linear_combination f-g
  have f := congrArg (fun v=> v ⬝ᵥ y) zero
  have g := congrArg (fun v=> v ⬝ᵥ z) zero
  simp only [n,add_dotProduct,smul_dotProduct,a.fn,a.nf,a.nn,a.fz,mul_zero,
    smul_eq_mul,mul_one,add_zero,zero_add,zero_dotProduct] at f g
  exact ⟨f,g⟩

end Beam
