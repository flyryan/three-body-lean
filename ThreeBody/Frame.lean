module

public import ThreeBody.Spin

/-! # Symmetric velocity representation on a noncollinear open arc -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

namespace Euler.Path
variable (P : Path E)

def left (t : ℝ) := (P.detGram t)⁻¹ •
  (‖P.y t‖^2 • P.x t - ⟪P.x t,P.y t⟫ • P.y t)
def right (t : ℝ) := (P.detGram t)⁻¹ •
  (‖P.x t‖^2 • P.y t - ⟪P.x t,P.y t⟫ • P.x t)

def tensor (t : ℝ) : Form :=
  ⟨⟪P.v t,P.left t⟫, ⟪P.w t,P.left t⟫, ⟪P.w t,P.right t⟫⟩

lemma dual {t : ℝ} (h : 0 < P.detGram t) :
    ⟪P.x t,P.left t⟫ = 1 ∧ ⟪P.y t,P.left t⟫ = 0 ∧
    ⟪P.x t,P.right t⟫ = 0 ∧ ⟪P.y t,P.right t⟫ = 1 := by
  simp only [left,right,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm (P.x t) (P.y t)]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> unfold detGram <;> ring

lemma coefficients {t : ℝ} (h : 0 < P.detGram t) {a b : ℝ}
    (he : a • P.x t + b • P.y t = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨hx,hy,hz,hw⟩ := P.dual h
  have h1 := congrArg (fun u => ⟪u,P.left t⟫) he
  have h2 := congrArg (fun u => ⟪u,P.right t⟫) he
  simp only [inner_add_left,real_inner_smul_left,hx,hy,hz,hw,mul_one,mul_zero,zero_add,
    add_zero,inner_zero_left] at h1 h2
  exact ⟨h1,h2⟩

lemma representation {t : ℝ} (h : 0 < P.detGram t) (hs : ∀ u z, spin P u z t = 0) :
    P.v t = (P.tensor t).X (P.x t) (P.y t) ∧
    P.w t = (P.tensor t).Y (P.x t) (P.y t) := by
  obtain ⟨hx,hy,hz,hw⟩ := P.dual h
  have hc := hs (P.left t) (P.right t)
  simp only [spin,hx,hy,hz,hw] at hc
  have hb : ⟪P.v t,P.right t⟫ = ⟪P.w t,P.left t⟫ := by linarith
  constructor
  · apply ext_inner_right ℝ
    intro z
    have ht := hs (P.left t) z
    simp only [spin,hx,hy] at ht
    simp only [Form.X,tensor,inner_add_left,real_inner_smul_left]
    linarith
  · apply ext_inner_right ℝ
    intro z
    have ht := hs (P.right t) z
    simp only [spin,hz,hw,hb] at ht
    simp only [Form.Y,tensor,inner_add_left,real_inner_smul_left]
    linarith

end Euler.Path

structure Form.Jet (R : ℝ → Form) (L : Form) (t : ℝ) : Prop where
  da : HasDerivAt (fun s => (R s).a) ((R t).flow L).a t
  db : HasDerivAt (fun s => (R s).b) ((R t).flow L).b t
  dc : HasDerivAt (fun s => (R s).c) ((R t).flow L).c t

lemma form_jet {P : Path E} {R : ℝ → Form} {t : ℝ} {L : Form}
    (hu : 0 < P.detGram t)
    (hx : HasDerivAt P.x (P.v t) t) (hy : HasDerivAt P.y (P.w t) t)
    (hv : HasDerivAt P.v (-L.X (P.x t) (P.y t)) t)
    (hw : HasDerivAt P.w (-L.Y (P.x t) (P.y t)) t)
    (ha : DifferentiableAt ℝ (fun s => (R s).a) t)
    (hb : DifferentiableAt ℝ (fun s => (R s).b) t)
    (hc : DifferentiableAt ℝ (fun s => (R s).c) t)
    (he : ∀ᶠ s in 𝓝 t, P.v s = (R s).X (P.x s) (P.y s) ∧
      P.w s = (R s).Y (P.x s) (P.y s)) : Form.Jet R L t := by
  let A := deriv (fun s => (R s).a) t
  let B := deriv (fun s => (R s).b) t
  let C := deriv (fun s => (R s).c) t
  have h1 := (ha.hasDerivAt.smul hx).add (hb.hasDerivAt.smul hy)
  have h2 := (hb.hasDerivAt.smul hx).add (hc.hasDerivAt.smul hy)
  have e1 := hv.unique (h1.congr_of_eventuallyEq (he.mono fun _ e => e.1))
  have e2 := hw.unique (h2.congr_of_eventuallyEq (he.mono fun _ e => e.2))
  obtain ⟨ev,ew⟩ := he.self_of_nhds
  rw [ev,ew] at e1 e2
  have hi : (A - ((R t).flow L).a) • P.x t + (B - ((R t).flow L).b) • P.y t = 0 := by
    simp only [Form.flow,Form.sq,A,B]
    simp only [Form.X,Form.Y] at e1
    conv_rhs => rw [← sub_self (-(L.a • P.x t + L.b • P.y t))]; lhs; rw [e1]
    module
  have hj : (B - ((R t).flow L).b) • P.x t + (C - ((R t).flow L).c) • P.y t = 0 := by
    simp only [Form.flow,Form.sq,B,C]
    simp only [Form.X,Form.Y] at e2
    conv_rhs => rw [← sub_self (-(L.b • P.x t + L.c • P.y t))]; lhs; rw [e2]
    module
  obtain ⟨ha',hb'⟩ := P.coefficients hu hi
  have hc' := (P.coefficients hu hj).2
  exact ⟨(sub_eq_zero.mp ha' : A = _ ) ▸ (show HasDerivAt _ A t from ha.hasDerivAt),
    (sub_eq_zero.mp hb' : B = _) ▸ (show HasDerivAt _ B t from hb.hasDerivAt),
    (sub_eq_zero.mp hc' : C = _) ▸ (show HasDerivAt _ C t from hc.hasDerivAt)⟩

namespace Motion
variable [Nonempty ι] {D : Euler ι} {T : ℝ} {P : Path E} {J : ℝ → ℝ}
variable (H : Motion D T P) (V : Virial T P J) (U : Unaligned P T)
include H V U

lemma rep {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P.v t = (P.tensor t).X (P.x t) (P.y t) ∧
    P.w t = (P.tensor t).Y (P.x t) (P.y t) :=
  P.representation (U t ht) (H.no_spin V ht)

lemma jet {t : ℝ} (ht : t ∈ Ioo 0 T) : Form.Jet P.tensor (D.force (P.x t) (P.y t)) t := by
  have hx := (H.dx t ht).differentiableAt
  have hy := (H.dy t ht).differentiableAt
  have hv := (H.dv t ht).differentiableAt
  have hw := (H.dw t ht).differentiableAt
  have ha := (H.dx t ht).norm_sq.differentiableAt
  have hb := hx.inner ℝ hy
  have hc := (H.dy t ht).norm_sq.differentiableAt
  have hi : DifferentiableAt ℝ (fun s => (P.detGram s)⁻¹) t :=
    ((ha.mul hc).sub (hb.pow 2)).inv (U t ht).ne'
  have hl : DifferentiableAt ℝ P.left t := hi.smul ((hc.smul hx).sub (hb.smul hy))
  have hr : DifferentiableAt ℝ P.right t := hi.smul ((ha.smul hy).sub (hb.smul hx))
  apply form_jet (U t ht) (H.dx t ht) (H.dy t ht) (H.dv t ht) (H.dw t ht)
    (hv.inner ℝ hl) (hw.inner ℝ hl) (hw.inner ℝ hr)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact H.rep V U hs

end Motion
end ThreeBody
