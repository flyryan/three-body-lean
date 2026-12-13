module

public import ThreeBody.SpaceTangents

/-! # The closure, fiber and gauge constraints have zero derivative -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma flow₁ (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => (z s).1.1) (k • X₁ M (z t)) t ∧
    HasDerivAt (fun s => (z s).2.1)
      (k • (Y₁ M e (z t) - (2:ℝ) • Lt (z t).1.1 (delta M e (z t)))) t :=
  ⟨hz.fst.fst,hz.snd.fst⟩

lemma flow₂ (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => (z s).1.2.1) (k • X₂ M (z t)) t ∧
    HasDerivAt (fun s => (z s).2.2.1)
      (k • (Y₂ M e (z t) - (2:ℝ) • Lt (z t).1.2.1 (delta M e (z t)))) t :=
  ⟨hz.fst.snd.fst,hz.snd.snd.fst⟩

lemma flow₃ (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => (z s).1.2.2) (k • X₃ M (z t)) t ∧
    HasDerivAt (fun s => (z s).2.2.2)
      (k • (Y₃ M e (z t) - (2:ℝ) • Lt (z t).1.2.2 (delta M e (z t)))) t :=
  ⟨hz.fst.snd.snd,hz.snd.snd.snd⟩

theorem closure_deriv (_hp : 0 < R (z t)) (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => closure (z s)) 0 t := by
  have h := ((Q_deriv (flow₁ hz).1).add (Q_deriv (flow₂ hz).1)).add (Q_deriv (flow₃ hz).1)
  rw [← smul_add,← smul_add,← smul_add,← smul_add,total_X,smul_zero] at h
  exact h

lemma fiber₁_deriv (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => ⟪J (z s).1.1,(z s).2.1⟫) 0 t := by
  obtain ⟨x,y⟩ := flow₁ hz
  unfold X₁ at x
  unfold Y₁ at y
  exact fiber_edge (k := k) (t := t) (h := α₁ M * r₂ (z t) * r₃ (z t))
    (A := A₁ M e (z t)) (D := D₁ M (z t)) (d := delta M e (z t)) x y

lemma fiber₂_deriv (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => ⟪J (z s).1.2.1,(z s).2.2.1⟫) 0 t := by
  obtain ⟨x,y⟩ := flow₂ hz
  unfold X₂ at x
  unfold Y₂ at y
  exact fiber_edge (k := k) (t := t) (h := α₂ M * r₃ (z t) * r₁ (z t))
    (A := A₂ M e (z t)) (D := D₂ M (z t)) (d := delta M e (z t)) x y

lemma fiber₃_deriv (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => ⟪J (z s).1.2.2,(z s).2.2.2⟫) 0 t := by
  obtain ⟨x,y⟩ := flow₃ hz
  unfold X₃ at x
  unfold Y₃ at y
  exact fiber_edge (k := k) (t := t) (h := α₃ M * r₁ (z t) * r₂ (z t))
    (A := A₃ M e (z t)) (D := D₃ M (z t)) (d := delta M e (z t)) x y

theorem fiber_deriv (_hp : 0 < R (z t)) (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => fiber (z s)) 0 t :=
  (fiber₁_deriv hz).prodMk ((fiber₂_deriv hz).prodMk (fiber₃_deriv hz))

lemma delta_eq (M : Masses) (e : ℝ) (hp : 0 < R p) :
    R p • delta M e p =
      db p.1.1 p.2.1 (X₁ M p) (Y₁ M e p) +
      db p.1.2.1 p.2.2.1 (X₂ M p) (Y₂ M e p) +
      db p.1.2.2 p.2.2.2 (X₃ M p) (Y₃ M e p) := by
  rw [delta,smul_inv_smul₀ hp.ne']

theorem gauge_deriv (hp : 0 < R (z t)) (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => gauge (z s)) 0 t := by
  have h := ((B_deriv (flow₁ hz).1 (flow₁ hz).2).add
    (B_deriv (flow₂ hz).1 (flow₂ hz).2)).add (B_deriv (flow₃ hz).1 (flow₃ hz).2)
  rw [db_shift,db_shift,db_shift,← smul_add,← smul_add] at h
  convert! h using 1
  rw [sub_add_sub_comm,sub_add_sub_comm,← delta_eq M e hp]
  unfold R r₁ r₂ r₃
  module

end ThreeBody.Space
