module

public import ThreeBody.Spatial
public import ThreeBody.Relabel

/-! # Transposing the two inner labels throughout a maximal motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


namespace Transpose
open ThreeBody.Relabel (flip_accel)

def swap (f : ℝ → Triple3) := fun t => Relabel.flip (f t)

lemma total (M : Masses) : (Relabel.reverse M).total = M.total := by
  unfold Masses.total Relabel.reverse
  dsimp only
  ring

lemma center (M : Masses) (P : Triple3) : (Relabel.reverse M).center (Relabel.flip P) = M.center P := by
  simp only [Masses.center,total,Relabel.flip]
  unfold Relabel.reverse
  module

lemma spread (M : Masses) (P : Triple3) : (Relabel.reverse M).spread (Relabel.flip P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,Relabel.flip,total]
  rw [norm_sub_rev P.2.1 P.2.2]
  unfold Relabel.reverse
  ring

lemma energy (M : Masses) (P V : Triple3) :
    (Relabel.reverse M).energyOf (Relabel.flip P) (Relabel.flip V) = M.energyOf P V := by
  rw [Masses.energyOf,spread,Masses.energyOf]
  simp only [Masses.binding,Relabel.flip]
  rw [norm_sub_rev P.2.1 P.2.2]
  unfold Relabel.reverse
  ring

lemma ordinary (P : Triple3) : Sundman.ordinary (Relabel.flip P) ↔ Sundman.ordinary P := by
  simp only [ordinary_edges,Relabel.flip,sub_ne_zero]
  grind

lemma rate (h : HasDerivAt f V t) : HasDerivAt (swap f) (Relabel.flip V) t :=
  h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)

lemma reverse_edge {p q : ℝ → E} (h : Crossing p q t) :
    Crossing (fun u => -p u) q t := by
  obtain ⟨hh,d,hd,he⟩ := h
  refine ⟨hh,-d,by rw [norm_neg,hd],?_⟩
  simpa only [unitEdge,norm_neg,smul_neg] using he.neg

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (swap f t)) :
    (Relabel.reverse M).energyOf (swap f t) (deriv (swap f) t) = e ∧
    DifferentiableAt ℝ (swap f) t ∧
    HasDerivAt (deriv (swap f)) ((Relabel.reverse M).accel (swap f t)) t := by
  have hj := (ordinary _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := rate hd.hasDerivAt
  refine ⟨by rw [hh.deriv,swap,energy,he],hh.differentiableAt,?_⟩
  rw [show (Relabel.reverse M).accel (swap f t) = Relabel.flip (M.accel (f t)) from (flip_accel M _).symm]
  apply (rate ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (rate (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight (Relabel.reverse M) e D (swap f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [swap,spread];exact hx.apart,
    hx.cont.fst.prodMk_nhds (hx.cont.snd.snd.prodMk_nhds hx.cont.snd.fst),?_,
    regular A ht,?_,?_,?_⟩
  · simp only [swap,center];exact hx.center
  · intro he
    simpa only [neg_sub,swap,Relabel.flip] using reverse_edge (hx.last he.symm)
  · intro he
    simpa only [neg_sub,swap,Relabel.flip] using reverse_edge (hx.second he.symm)
  intro he
  simpa only [neg_sub,swap,Relabel.flip] using reverse_edge (hx.first he.symm)

lemma cont : Continuous (Relabel.flip (E:=E)) :=
  continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)

lemma momentum (M : Masses) (P V : Triple3) (x y : E) :
    (Relabel.reverse M).angular (Relabel.flip P) (Relabel.flip V) x y =
    M.angular P V x y := by
  simp only [Masses.angular,Masses.relative,components,Relabel.flip,total,Real.inner_apply]
  unfold Relabel.reverse
  ring

lemma centered_flip (M : Masses) (P : Triple3) :
    centered (Relabel.reverse M) (Relabel.flip P) = Relabel.flip (centered M P) := by
  rw [centered,centered,center]
  rfl

lemma lengths (P : Triple3) :
    (‖(Relabel.flip P).2.1-(Relabel.flip P).1‖,
     ‖(Relabel.flip P).2.2-(Relabel.flip P).2.1‖,
     ‖(Relabel.flip P).1-(Relabel.flip P).2.2‖) =
    (‖P.1-P.2.2‖,‖P.2.2-P.2.1‖,‖P.2.1-P.1‖) :=
  Prod.ext (norm_sub_rev _ _) (Prod.ext (norm_sub_rev _ _) (norm_sub_rev _ _))

theorem maximal (H : MaximalFlight M P V D f) :
    MaximalFlight (Relabel.reverse M) (Relabel.flip P) (Relabel.flip V) D (swap f) := by
  refine ⟨?_,congrArg Relabel.flip H.position,rate H.velocity,?_,?_,?_,?_⟩
  · rw [energy]
    exact flight H.flight
  · intro s hs t ht
    simpa only [swap,ordinary] using H.finite _ hs _ ht
  · rw [center,center]
    exact ⟨fun hb => (cont.tendsto _).comp (H.ends.1 hb),
      fun hb => (cont.tendsto _).comp (H.ends.2 hb)⟩
  · intro x y hx
    rw [momentum] at hx
    exact H.all _ _ hx
  intro h U g hg hg₀ hg'
  obtain ⟨hs,he⟩ := H.longest h U (swap g) (flight hg) (congrArg Relabel.flip hg₀) (rate hg')
  exact ⟨hs,fun _ ha => congrArg Relabel.flip (he ha)⟩

end Transpose

end ThreeBody.Space.Congruence
