module

public import ThreeBody.SpaceRayNorm

/-! # Angular and weighted uniqueness of the three edge lifts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

variable {q : Phase}

lemma zero_turn {u v w y : U} (hu : u = 0) (hv : v = 0)
    (hw : 0 < ‖w‖^2) (he : ‖w‖^2 = ‖y‖^2) (hd : ray w = ray y) :
    ∃ g : Turn, turn g u = v ∧ turn g w = y := by
  obtain ⟨g,hg⟩ := fiber_turn hw (ray_cancel hw he hd)
  exact ⟨g,by rw [hu,hv,map_zero],hg⟩

lemma pair_unique {a b : ℝ} {x y u v : E}
    (ha : 0 < a) (hb : 0 < b) (hx : a • x + b • y = 0)
    (hu : a • u + b • v = 0) (hd : x-y = u-v) : x = u ∧ y = v := by
  have h := sub_eq_sub_iff_sub_eq_sub.mp hd
  have hh : (a+b) • (x-u) = 0 := by
    rw [add_smul]
    calc
      _ = a • (x-u) + b • (y-v) := by rw [h]
      _ = 0 := by rw [smul_sub,smul_sub,sub_add_sub_comm,hx,hu,sub_zero]
  have he := (smul_eq_zero.mp hh).resolve_left (add_pos ha hb).ne'
  exact ⟨sub_eq_zero.mp he,sub_eq_zero.mp (h.symm.trans he)⟩

lemma Valid.far_turn₁ (H : Valid M e p) (I : Valid M e q) (hr : 0 < r₁ p)
    (hx : pos M p = pos M q) (hm : P₁ p = P₁ q) :
    ∃ g : Turn, turn g p.1.1 = q.1.1 ∧ turn g p.2.1 = q.2.1 := by
  have h : ⟪J p.1.1,p.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.1) H.horizontal
  have f : ⟪J q.1.1,q.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.1) I.horizontal
  exact fiber_joint hr (H.same_edges I hx).1 h f hm

lemma Valid.short_turn₁ (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hq : 0 < R q) (hz : r₁ p = 0) (hz' : r₁ q = 0) (hd : ray p.2.1 = ray q.2.1) :
    ∃ g : Turn, turn g p.1.1 = q.1.1 ∧ turn g p.2.1 = q.2.1 :=
  zero_turn ((r₁_eq p).mp hz) ((r₁_eq q).mp hz') (H.moving₁ hp hz)
    ((H.impact₁ hp hz).trans (I.impact₁ hq hz').symm) hd

lemma Valid.far_turn₂ (H : Valid M e p) (I : Valid M e q) (hr : 0 < r₂ p)
    (hx : pos M p = pos M q) (hm : P₂ p = P₂ q) :
    ∃ g : Turn, turn g p.1.2.1 = q.1.2.1 ∧ turn g p.2.2.1 = q.2.2.1 := by
  have h : ⟪J p.1.2.1,p.2.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.1) H.horizontal
  have f : ⟪J q.1.2.1,q.2.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.1) I.horizontal
  exact fiber_joint hr (H.same_edges I hx).2.1 h f hm

lemma Valid.short_turn₂ (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hq : 0 < R q) (hz : r₂ p = 0) (hz' : r₂ q = 0) (hd : ray p.2.2.1 = ray q.2.2.1) :
    ∃ g : Turn, turn g p.1.2.1 = q.1.2.1 ∧ turn g p.2.2.1 = q.2.2.1 :=
  zero_turn ((r₂_eq p).mp hz) ((r₂_eq q).mp hz') (H.moving₂ hp hz)
    ((H.impact₂ hp hz).trans (I.impact₂ hq hz').symm) hd

lemma Valid.far_turn₃ (H : Valid M e p) (I : Valid M e q) (hr : 0 < r₃ p)
    (hx : pos M p = pos M q) (hm : P₃ p = P₃ q) :
    ∃ g : Turn, turn g p.1.2.2 = q.1.2.2 ∧ turn g p.2.2.2 = q.2.2.2 := by
  have h : ⟪J p.1.2.2,p.2.2.2⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.2) H.horizontal
  have f : ⟪J q.1.2.2,q.2.2.2⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.2) I.horizontal
  exact fiber_joint hr (H.same_edges I hx).2.2 h f hm

lemma Valid.short_turn₃ (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hq : 0 < R q) (hz : r₃ p = 0) (hz' : r₃ q = 0) (hd : ray p.2.2.2 = ray q.2.2.2) :
    ∃ g : Turn, turn g p.1.2.2 = q.1.2.2 ∧ turn g p.2.2.2 = q.2.2.2 :=
  zero_turn ((r₃_eq p).mp hz) ((r₃_eq q).mp hz') (H.moving₃ hp hz)
    ((H.impact₃ hp hz).trans (I.impact₃ hq hz').symm) hd


end ThreeBody.Space
