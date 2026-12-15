module

public import ThreeBody.SpaceFlyoutDichotomy

/-! # Cyclic relabeling of arbitrary spatial flights through binary collisions -/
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

namespace Cycle

def masses (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩

def labels (P : Triple3) : Triple3 := (P.2.1,P.2.2,P.1)

def next (f : ℝ → Triple3) : ℝ → Triple3 := fun t => labels (f t)

lemma cont : Continuous labels := continuous_snd.fst.prodMk
  (continuous_snd.snd.prodMk continuous_fst)

lemma total (M : Masses) : (masses M).total = M.total := by
  simp only [Masses.total,masses]
  ring

lemma size (M : Masses) : weight (masses M) = weight M := by
  simp only [weight,masses]
  ring

lemma level (M : Masses) (e : ℝ) : scale (masses M) e = scale M e := by
  rw [scale,size,scale]

lemma rate (M : Masses) : Detection.slope (masses M) = Detection.slope M := by
  rw [Detection.slope,Detection.gravity,total]
  rfl

lemma center (M : Masses) (P : Triple3) :
    (masses M).center (labels P) = M.center P := by
  simp only [Masses.center,total,labels]
  unfold masses
  module

lemma spread (M : Masses) (P : Triple3) :
    (masses M).spread (labels P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,labels,total]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  unfold masses
  ring

lemma energy (M : Masses) (P Z : Triple3) :
    (masses M).energyOf (labels P) (labels Z) = M.energyOf P Z := by
  rw [Masses.energyOf,spread,Masses.energyOf]
  simp only [Masses.binding,labels]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  unfold masses
  ring

lemma reverse_pair (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [←neg_sub y x,pull,norm_neg,pull,smul_neg]

lemma accel (M : Masses) (P : Triple3) :
    (masses M).accel (labels P) = labels (M.accel P) := by
  simp only [Masses.accel,masses,labels]
  rw [reverse_pair P.1 P.2.1,reverse_pair P.1 P.2.2]
  apply Prod.ext
  · dsimp only; module
  apply Prod.ext <;> dsimp only <;> module

lemma ordinary (P : Triple3) : Sundman.ordinary (labels P) ↔ Sundman.ordinary P := by
  rw [ordinary_edges,ordinary_edges]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

lemma deriv_labels (h : HasDerivAt f Z t) :
    HasDerivAt (next f) (labels Z) t :=
  h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (next f t)) :
    (masses M).energyOf (next f t) (deriv (next f) t) = e ∧
    DifferentiableAt ℝ (next f) t ∧
    HasDerivAt (deriv (next f)) ((masses M).accel (next f t)) t := by
  have hj := (ordinary _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := deriv_labels hd.hasDerivAt
  refine ⟨by rw [hh.deriv,next,energy,he],hh.differentiableAt,?_⟩
  rw [show (masses M).accel (next f t) = labels (M.accel (f t)) from accel M _]
  apply (deriv_labels ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (deriv_labels (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight (masses M) e D (next f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [next,spread];exact hx.apart,cont.continuousAt.comp hx.cont,?_,
    regular A ht,hx.second,hx.last,hx.first⟩
  simp only [next,center]
  exact hx.center

theorem journey_next (H : Journey M e D f) : Journey (masses M) e D (next f) := by
  refine ⟨flight H.toFlight,?_⟩
  intro hb
  obtain ⟨x,hx⟩ := H.endpt hb
  exact ⟨x,(cont.tendsto _).comp hx⟩

theorem short (h : Short M e L) : Short (masses M) e L :=
  ⟨h.pos,by rw [size];exact h.holds⟩

end Cycle

end Ejection
end Tidal

end ThreeBody.Space
