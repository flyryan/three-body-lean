module

public import LineNormal.Frame

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


open LineBasis (flowProfile)

def standard (u v : ℝ) : Row Label ℝ := fun i=>![sites u v i,0,0]

def vertical (m : Label→ℝ) (P : LineBasis.Profile) :=
  |LineGuard.factor m/P.2.1| * Real.sqrt P.2.2.2

def horizontal (m : Label→ℝ) (u v : ℝ) (P : LineBasis.Profile) (i : Label) :=
  (LineGuard.factor m/P.2.1)*(P.2.2.1*sites u v i + shape 1 P.1 i)

def record (m : Label→ℝ) (u v : ℝ) (P : LineBasis.Profile) : Row Label ℝ :=
  fun i => ![horizontal m u v P i,2*horizontal m u v P i,vertical m P*sites u v i]

lemma first_col (a : Oblique U B x y z σ α β γ u v) (m : Label→ℝ) (ν : ℝ) :
    ((origin a ν).center m U B).vel U = standard u v := by
  funext i
  rw [Shift.vel_center]
  change |σ|⁻¹ • change x y z σ (U i - U 0) = _
  rw [read_U a,inv_smul_smul₀ (abs_pos.mpr a.ne).ne']
  rfl

lemma second_col (a : Oblique U B x y z σ α β γ u v)
    (h : Central m I Q V₀ U B ν) (i : Label) :
    ((origin a ν).center m U B).intercept m U B i =
      (σ*|σ|) • ![β*axis B 0 y i,axis B 0 y i,γ*σ*sites u v i] := by
  have d:=abs_pos.mpr a.ne
  rw [Shift.intercept_center,h.inward 0 i,map_smul]
  simp only [origin,read_B a,smul_add]
  rw [show |σ|^3*(2*ν*Real.log (|σ|^3)-α)*|σ|⁻¹=
    |σ|^2*(2*ν*Real.log (|σ|^3)-α) by field_simp]
  rw [smul_smul (|σ|^2) (σ/|σ|),show |σ|^2*(σ/|σ|)=σ*|σ| by field_simp]
  module

lemma amount (a : σ≠0) (k : 0<m 0) (z : δ≠0) :
    LineGuard.factor m/(flowProfile m σ (1/2) δ t p γ).2.1=σ*|σ| *(δ/2) := by
  have w : LineGuard.factor m≠0:= by unfold LineGuard.factor;positivity
  have n:=abs_pos.mpr a
  simp only [flowProfile, LineBasis.profile]
  field_simp
  simp [sq_abs]

lemma transverse (a : σ≠0) (k : 0<m 0) (z : δ≠0) (g : 0<γ) :
    vertical m (flowProfile m σ (1/2) δ t p γ)=σ*|σ| *(γ*σ) := by
  rw [vertical,amount a k z]
  simp only [flowProfile,LineBasis.profile,Real.sqrt_sq_eq_abs,←abs_mul]
  rw [show σ*|σ| *(δ/2)*(σ*γ/(1/2*δ))=σ*|σ| *(γ*σ) by field_simp]
  rw [abs_of_pos]
  rw [show σ*|σ| *(γ*σ)=σ^2*|σ| *γ by ring]
  positivity

lemma sideways (a : σ≠0) (k : 0<m 0) (z : δ≠0)
    (r : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i) (i : Label) :
    horizontal m u v (flowProfile m σ (1/2) δ t p γ) i=σ*|σ| * (1/2*axis B 0 y i) := by
  have h : shape 1 (t/δ) i=shape δ t i/δ:=by
    fin_cases i <;> simp [shape,z]
  rw [horizontal,amount a k z,r]
  simp only [flowProfile,LineBasis.profile,h]
  field_simp

lemma recorded (a : Oblique U B x y z σ α (1/2) γ u v)
    (h : Central m I Q V₀ U B ν) (e : δ≠0)
    (r : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i) :
    ((origin a ν).center m U B).intercept m U B =
      record m u v (flowProfile m σ (1/2) δ t p γ) := by
  funext i
  rw [second_col a h,record,sideways a.ne (h.run.mass 0) e r,
    transverse a.ne (h.run.mass 0) e a.positive]
  funext j
  fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul,Matrix.cons_val,Fin.zero_eta,
    Fin.reduceFinMk] <;> ring

end LineNormal
