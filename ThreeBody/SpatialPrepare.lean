module

public import ThreeBody.SpatialSeeds
public import ThreeBody.SpaceCertRange

/-! # The initial polynomial state is a finite expression in the physical data -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {X : Triple3} {i : Choices} {ε : ℝ} {l r : ℚ} {N : ℕ}

def momenta (M : Masses) (V : Triple3) (a b c : ℝ) : Triple3 :=
  let w := centered M V
  let y := -(M.m₂ • w.2.1)
  let z := M.m₁ • w.1
  let d := (a+b+c)⁻¹ • (b • y + c • z)
  (0-d,y-d,z-d)

lemma prepare_momenta (M : Masses) (V : Triple3) (h : 0 < a+b+c) :
    let v := momenta M V a b c
    a • v.1 + b • v.2.1 + c • v.2.2 = 0 ∧ fromP M v.1 v.2.1 v.2.2 = centered M V := by
  let w := centered M V
  let y := -(M.m₂ • w.2.1)
  let z := M.m₁ • w.1
  let d := (a+b+c)⁻¹ • (b • y + c • z)
  change a • (0-d) + b • (y-d) + c • (z-d) = 0 ∧ fromP M (0-d) (y-d) (z-d) = w
  constructor
  · have he : (a+b+c) • d = b • y + c • z := smul_inv_smul₀ h.ne' _
    calc
      _ = (b • y + c • z) - (a+b+c) • d := by module
      _ = 0 := sub_eq_zero.mpr he.symm
  have hh := fromP_shift M 1 0 y z d
  simp only [one_smul] at hh
  exact hh.trans (fromP_centered M (center_zero M V))

def makePhase (M : Masses) (V : Triple3) (u v w : U) : Phase :=
  let q := momenta M V (‖u‖^2) (‖v‖^2) (‖w‖^2)
  ((u,v,w),canon u q.1,canon v q.2.1,canon w q.2.2)

def prepare (M : Masses) (X V : Triple3) (i : Choices) : Phase :=
  let r := rootTriple X i
  makePhase M V r.1 r.2.1 r.2.2

structure Ready (M : Masses) (X V : Triple3) (p : Phase) : Prop where
  valid : Valid M (M.energyOf X V) p
  regular : 0 < vol p
  position : pos M p = centered M X
  velocity : vel M p = centered M V

theorem make_ready (M : Masses) (X V : Triple3) {u v w : U}
    (hu : Space.Q u = X.2.1-X.1) (hv : Space.Q v = X.2.2-X.2.1)
    (hw : Space.Q w = X.1-X.2.2) (ha : 0 < ‖u‖^2) (hb : 0 < ‖v‖^2) (hc : 0 < ‖w‖^2) :
    Ready M X V (makePhase M V u v w) := by
  let q := momenta M V (‖u‖^2) (‖v‖^2) (‖w‖^2)
  have hg := prepare_momenta M V (add_pos (add_pos ha hb) hc)
  let p := makePhase M V u v w
  have hp : 0 < vol p := (vol_pos p).mpr ⟨ha,hb,hc⟩
  have hf : fiber p = 0 := by
    simp only [fiber,p,makePhase,canon_horizontal]
    rfl
  have hpos : pos M p = centered M X := by
    change centered M (0,Space.Q u,-Space.Q w) = _
    rw [hu,hw,anchor]
  have hvel : vel M p = centered M V := by
    change fromP M (P u (canon u q.1)) (P v (canon v q.2.1)) (P w (canon w q.2.2)) = _
    rw [canon_P ha,canon_P hb,canon_P hc]
    exact hg.2
  have he : edgePotential M p = M.binding X := by
    change c₁ M/‖u‖^2 + c₂ M/‖v‖^2 + c₃ M/‖w‖^2 = _
    rw [← Q_norm,← Q_norm,← Q_norm,hu,hv,hw,norm_sub_rev X.1]
    unfold Masses.binding c₁ c₂ c₃
    ring
  refine ⟨⟨?_,?_,hf,?_⟩,hp,hpos,hvel⟩
  · change K M (M.energyOf X V) p = 0
    rw [K_ordinary M _ hp hf,hvel,centered_spread,he,Masses.energyOf,sub_self,mul_zero]
  · change Space.Q u + Space.Q v + Space.Q w = 0
    rw [hu,hv,hw]
    abel
  · change B u (canon u q.1) + B v (canon v q.2.1) + B w (canon w q.2.2) = 0
    rw [canon_B,canon_B,canon_B]
    exact hg.1

theorem Covers.ready (H : Covers i X) (M : Masses) (V : Triple3) :
    Ready M X V (prepare M X V i) := by
  obtain ⟨a,b,c⟩ := H.roots
  obtain ⟨d,e,f⟩ := H.positive
  exact make_ready M X V a b c d e f

theorem Ready.run (H : Ready M X V p) : ∃ z, Start M X V z ∧ z 0 = p := by
  obtain ⟨z,⟨hz,I⟩,_⟩ := unique_run (R_pos H.regular) H.valid
  subst p
  exact ⟨z,⟨I,H.regular,H.position,H.velocity⟩,rfl⟩

end ThreeBody.Space
