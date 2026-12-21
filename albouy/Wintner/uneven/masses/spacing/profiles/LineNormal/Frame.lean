module

public import LineNormal.Relative

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


def spin (x y z : V ℝ) : V ℝ →ₗ[ℝ] V ℝ where
  toFun w:= ![w ⬝ᵥ x,w ⬝ᵥ y,w ⬝ᵥ z]
  map_add' a b := by funext i;fin_cases i <;> simp [add_dotProduct]
  map_smul' a b := by funext i;fin_cases i <;> simp [smul_dotProduct]

def change (x y z : V ℝ) (σ : ℝ) : V ℝ →L[ℝ] V ℝ :=
  (σ/|σ|) • (spin x y z).toContinuousLinearMap

lemma change_eq (x y z w : V ℝ) (σ : ℝ) :
    change x y z σ w = (σ/|σ|) • ![w ⬝ᵥ x,w ⬝ᵥ y,w ⬝ᵥ z] := rfl

lemma rigid (o : Ortho x y z) (j : σ≠0) (w : V ℝ) :
    len (change x y z σ w)=len w := by
  have t : w ⬝ᵥ w = (w ⬝ᵥ x)*(w ⬝ᵥ x)+(w ⬝ᵥ y)*(w ⬝ᵥ y)+(w ⬝ᵥ z)*(w ⬝ᵥ z):=by
    have h:=congrArg (fun a=>a ⬝ᵥ w) (o.resolve w)
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm x w,
      dotProduct_comm y w,dotProduct_comm z w] at h
    exact h
  rw [len,len,change_eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,←sq,div_pow,sq_abs,div_self (pow_ne_zero _ j),one_mul,t,
    Matrix.vec3_dotProduct]
  rfl

def origin (a : Oblique U B x y z σ α β γ u v) (ν : ℝ) : Shift where
  c:=|σ|
  pos:=abs_pos.mpr a.ne
  R:=change x y z σ
  rigid:=rigid a.orthogonal a.ne
  delay:=|σ|^3 * (2*ν*Real.log (|σ|^3)-α)
  base:=0
  drift:=0

lemma read_U (a : Oblique U B x y z σ α β γ u v) (i : Label) :
    change x y z σ (U i-U 0)=|σ| • ![sites u v i,0,0] := by
  have n:=abs_pos.mpr a.ne
  have e:=a.orthogonal
  rw [a.step,change_eq,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    e.en,e.ef,e.ez]
  have o : sites u v 0=0:=rfl
  funext j
  rw [o]
  fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul,Matrix.cons_val, Fin.zero_eta,
    Fin.reduceFinMk,sub_zero,mul_zero,mul_one]
  field_simp
  rw [sq_abs]

lemma read_B (a : Oblique U B x y z σ α β γ u v) (i : Label) :
    change x y z σ (B i-B 0) = α • change x y z σ (U i-U 0) +
    (σ/|σ|) • ![β*axis B 0 y i,axis B 0 y i,γ*σ*sites u v i] := by
  have s:=a.shear i 0
  have r:=congrFun a.along i
  simp only [show axis U 0 x 0=0 by simp [axis],show axis B 0 y 0=0 by simp [axis],
    show axis B 0 x 0=0 by simp [axis],sub_zero,a.coord,Pi.smul_apply,smul_eq_mul] at s r
  rw [change_eq,read_U a i]
  change (σ/|σ|) • ![axis B 0 x i,axis B 0 y i,axis B 0 z i] = _
  rw [s,r]
  have n:=abs_pos.mpr a.ne
  funext j
  fin_cases j <;> simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Matrix.cons_val,
    Fin.zero_eta,Fin.reduceFinMk,mul_zero,zero_add]
  · field_simp
    rw [sq_abs]
    ring
  · ring

end LineNormal
