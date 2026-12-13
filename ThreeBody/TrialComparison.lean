module

public import ThreeBody.TrialBounds

/-! # Comparing a direct flight with a continuously rescaled trial

The quadratic form comes from the flight at the new duration. The
differentiated inequality only uses the two ordinary differential
equations, the inverse-distance tangent bound and a sum of squares.
-/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Form.Jet.pulled {R : ℝ → Form} {L : Form} {τ : ℝ → ℝ} {t r : ℝ}
    (H : Jet R L (τ t)) (h : HasDerivAt τ r t)
    {x y : ℝ → E} {v w : E} (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => (R (τ s)).Q (x s) (y s))
      (r*((R (τ t)).flow L).Q (x t) (y t) +
       2*(⟪(R (τ t)).X (x t) (y t),v⟫ + ⟪(R (τ t)).Y (x t) (y t),w⟫)) t := by
  convert! (((H.da.comp t h).mul hx.norm_sq).add (((H.db.comp t h).const_mul 2).mul
    (hx.inner ℝ hy))).add ((H.dc.comp t h).mul hy.norm_sq) using 1
  simp only [Q,X,Y,Function.comp_apply,inner_add_left,real_inner_smul_left,
    real_inner_comm (y t) v]
  ring

namespace Dilation

variable {ι : Type*} [Fintype ι] {D : Euler ι}

def raw (D : Euler ι) (P Q : Path E) (T h c t : ℝ) :=
  4*q T h t*Q.radial t - 6*Q.h D T*base T h t +
    4*rate T h^2/c*area T (Q.I T/T) (Q.h D T) t -
    3*P.radial (clock T h t) + 6*P.h D (changed T h)*clock T h t

def test (D : Euler ι) (P Q : Path E) (T h c t : ℝ) :=
  raw D P Q T h c t - q T h t^4*(P.tensor (clock T h t)).Q (Q.x t) (Q.y t)

lemma compare_terms (R : Form) {s c m a e b : ℝ} {p z x y v w : E}
    (hc : 0 < c) (hs : c ≤ s) (hm : ‖x‖^2+‖y‖^2 ≤ m)
    (hp : D.Regular p z) (hx : D.Regular x y)
    (he : ‖v‖^2+‖w‖^2 = 2*(D.V x y + e)) :
    0 ≤ 4*b*(⟪x,v⟫+⟪y,w⟫) + 4*s*(D.V x y+2*e) - 6*e*s + 4*b^2/c*m -
      3*((D.V p z+2*a)*s^3) + 6*a*s^3 -
      (4*s^3*b*R.Q x y + s^4*(s^3*(R.flow (D.force p z)).Q x y +
        2*(⟪R.X x y,v⟫+⟪R.Y x y,w⟫))) := by
  rw [Form.flow_eval]
  linarith only [pair R x y v w hc hs hm b,rescale hp hx (hc.trans_le hs),
    congrArg (fun u => s*u) he]

variable {P Q : Path E} {T h c t : ℝ}
variable (L : Valid T h c) (H : Flight D (changed T h) P) (G : Flight D T Q)
include L H G

set_option maxHeartbeats 800000 in
lemma step_nonneg (ht : t ∈ Ioo 0 T) :
    ∃ d ≥ 0, HasDerivAt (test D P Q T h c) d t := by
  have hm := L.interior ht
  have dg := dclock T h t
  have dq' := dq T h t
  have hjet := (H.fan.jet hm).pulled dg (G.flow t ht).dx (G.flow t ht).dy
  have h₁ := ((dq'.const_mul 4).mul (G.radial_deriv ht)).sub
    ((dbase T h t).const_mul (6*Q.h D T))
  have h₂ := (h₁.add ((darea T (Q.I T/T) (Q.h D T) t).const_mul
    (4*rate T h^2/c))).sub (((H.radial_deriv hm).comp t dg).const_mul 3)
  have hd := (h₂.add (dg.const_mul (6*P.h D (changed T h)))).sub
    ((dq'.pow 4).mul hjet)
  refine ⟨_,?_,hd⟩
  simp only [Euler.matrix_zero,Path.radial,Nat.cast_ofNat]
  have hh := compare_terms (P.tensor (clock T h t))
    (a := P.h D (changed T h)) (b := rate T h)
    L.floor (L.scale (Ioo_subset_Icc_self ht))
    (G.inertia_cap ht) (H.regular hm) (G.regular ht) (G.speed ht)
  norm_num at hh ⊢
  linarith only [hh]

theorem monotone : MonotoneOn (test D P Q T h c) (Ioo 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun _ ht => (step_nonneg L H G ht).choose_spec.2.continuousAt.continuousWithinAt
  · exact fun _ ht => (step_nonneg L H G (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨d,hn,hd⟩ := step_nonneg L H G (interior_subset ht)
  exact hd.deriv.symm ▸ hn

end Dilation
end ThreeBody
