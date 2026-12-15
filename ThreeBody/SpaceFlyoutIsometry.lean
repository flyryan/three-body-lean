module

public import ThreeBody.SpaceFlyoutDichotomy

/-! # Orthogonal changes of coordinates preserve the physical flight laws -/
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

namespace Frame
variable (F : E →ₗᵢ[ℝ] E)

def send (P : Triple3) : Triple3 := (F P.1,F P.2.1,F P.2.2)

lemma center (M : Masses) (P : Triple3) : M.center (send F P) = F (M.center P) := by
  simp only [Masses.center,send,map_smul,map_add]

lemma energy (M : Masses) (P Z : Triple3) :
    M.energyOf (send F P) (send F Z) = M.energyOf P Z := by
  simp only [Masses.energyOf,Masses.binding,Masses.spread,Masses.relative,
    send,←map_sub,F.norm_map,F.inner_map_map]

lemma spread (M : Masses) (P : Triple3) : M.spread (send F P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,send,←map_sub,F.inner_map_map]

lemma accel (M : Masses) (P : Triple3) :
    M.accel (send F P) = send F (M.accel P) := by
  have hx (x : E) : pull (F x) = F (pull x) := by rw [pull,F.norm_map,pull,map_smul]
  simp only [Masses.accel,send,←map_sub,hx]
  simp only [map_smul,map_add,map_sub,map_neg]

lemma ordinary (P : Triple3) : Sundman.ordinary (send F P) ↔ Sundman.ordinary P := by
  simp only [ordinary_edges,send,←map_sub,map_ne_zero_iff F F.injective]

lemma one_rate {g : ℝ → E} (h : HasDerivAt g x t) :
    HasDerivAt (fun s => F (g s)) (F x) t :=
  F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma three_rate (h : HasDerivAt f P t) :
    HasDerivAt (fun s => send F (f s)) (send F P) t :=
  (one_rate F h.fst).prodMk ((one_rate F h.snd.fst).prodMk (one_rate F h.snd.snd))

lemma crossing {g k : ℝ → E} (h : Crossing g k t) :
    Crossing (fun s => F (g s)) (fun s => F (k s)) t := by
  obtain ⟨hv,a,ha,hl⟩ := h
  refine ⟨(one_rate F hv.hasDerivAt).differentiableAt,F a,by rw [F.norm_map,ha],?_⟩
  simpa only [Function.comp_def,unitEdge,F.norm_map,map_smul] using
    (F.continuous.tendsto a).comp hl

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (send F (f t))) :
    M.energyOf (send F (f t)) (deriv (fun s => send F (f s)) t) = e ∧
    DifferentiableAt ℝ (fun s => send F (f s)) t ∧
    HasDerivAt (deriv (fun s => send F (f s))) (M.accel (send F (f t))) t := by
  have hj := (ordinary F _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := three_rate F hd.hasDerivAt
  refine ⟨by rw [hh.deriv,energy,he],hh.differentiableAt,?_⟩
  rw [accel]
  apply (three_rate F ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (three_rate F (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight M e D (fun u => send F (f u)) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [spread];exact hx.apart,?_,?_,regular F A ht,?_,?_,?_⟩
  · exact ((F.continuous.continuousAt.comp hx.cont.fst).prodMk_nhds
      ((F.continuous.continuousAt.comp hx.cont.snd.fst).prodMk_nhds
        (F.continuous.continuousAt.comp hx.cont.snd.snd)))
  · simp only [center]
    exact (one_rate F hx.center.hasDerivAt).differentiableAt
  · intro he
    simpa only [send,map_sub] using crossing F (hx.first (F.injective he))
  · intro he
    simpa only [send,map_sub] using crossing F (hx.second (F.injective he))
  intro he
  simpa only [send,map_sub] using crossing F (hx.last (F.injective he))

theorem fixed (H : MaximalFlight M Q V D f) (hq : send F Q = Q) (hv : send F V = V)
    (ht : t ∈ D) : send F (f t) = f t := by
  have hf := flight F H.flight
  have hr := three_rate F H.velocity
  rw [hv] at hr
  exact ((H.longest _ _ _ hf (by rw [H.position,hq]) hr).2 ht).symm

end Frame

end Ejection
end Tidal

end ThreeBody.Space
