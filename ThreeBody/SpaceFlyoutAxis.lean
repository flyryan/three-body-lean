module

public import ThreeBody.SpaceFlyoutIsometry

/-! # The invariant line and its signed internal coordinate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Line

/-- Real line embedded along the first coordinate. -/
def pt (s : ℝ) : E := !₂[s,0,0]

def flip : E →ₗᵢ[ℝ] E where
  toFun x := !₂[x 0,-x 1,-x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ac_rfl
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm3]

@[simp] lemma pt_proj (a : ℝ) : pt a 0 = a := by simp [pt]
@[simp] lemma pt_norm (a : ℝ) : ‖pt a‖ = |a| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  simp [norm3,pt]

@[simp] lemma pt_sub (a b : ℝ) : pt a - pt b = pt (a-b) := by
  ext i
  fin_cases i <;> simp [pt]

@[simp] lemma pt_zero : pt 0 = 0 := by
  ext i
  fin_cases i <;> simp [pt]

@[simp] lemma flip_pt (a : ℝ) : flip (pt a) = pt a := by
  ext i
  fin_cases i <;> simp [pt,flip]

lemma on_axis (h : flip x = x) : x = pt (x 0) := by
  have ha : -x 1 = x 1 := by simpa [flip] using congrArg (fun u : E => u 1) h
  have hb : -x 2 = x 2 := by simpa [flip] using congrArg (fun u : E => u 2) h
  ext i
  fin_cases i <;> simp [pt] <;> linarith

def Inline (P : Triple3) : Prop := Frame.send flip P = P

def coord (f : ℝ → Triple3) (t : ℝ) := pair (f t) 0

lemma coord_abs (h : Inline (f t)) : |coord f t| = innerRadius (f t) := by
  have hp : flip (pair (f t)) = pair (f t) := by
    rw [pair,map_sub]
    exact congrArg pair h
  have he := congrArg norm (on_axis hp)
  rw [pt_norm] at he
  exact he.symm

lemma coord_cont (h : Physical M e f t) : ContinuousAt (coord f) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.continuousAt.comp
    (h.cont.snd.snd.sub h.cont.snd.fst)

lemma coord_deriv (hd : HasDerivAt f Z t) :
    HasDerivAt (coord f) (pair Z 0) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).hasFDerivAt.comp_hasDerivAt t
    (pair_deriv hd)

lemma coord_rate (A : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (f t)) :
    HasDerivAt (deriv (coord f)) (pair (M.accel (f t)) 0) t := by
  have h := A.laws t ht
  apply (coord_deriv (h.regular ho).2.2).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near h.cont ho] with s hs hx
  exact (coord_deriv (hs.regular hx).2.1.hasDerivAt).deriv

lemma coord_le (x : E) : |x 0| ≤ ‖x‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,norm3]
  linarith only [sq_nonneg (x 1),sq_nonneg (x 2)]

end Line

end Ejection
end Tidal

end ThreeBody.Space
