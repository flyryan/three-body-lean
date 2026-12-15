module

public import ThreeBody.SpaceFlyoutCycle
public import ThreeBody.SpaceFlyoutAxis

/-! # Exchange the two members of a pair, including the limiting direction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

namespace Exchange

def masses (M : Masses) : Masses :=
  ⟨M.m₁,M.m₃,M.m₂,M.G,M.h₁,M.h₃,M.h₂,M.grav⟩

def labels (P : Triple3) : Triple3 := (P.1,P.2.2,P.2.1)
def next (f : ℝ → Triple3) := fun s => labels (f s)

lemma same (h : M.m₂ = M.m₃) : masses M = M := by
  cases M
  simp only [masses] at *
  cases h
  rfl

lemma total (M : Masses) : (masses M).total = M.total := by
  simp only [Masses.total,masses]
  ring

lemma continuous : Continuous labels :=
  continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)

lemma center (M : Masses) (P : Triple3) :
    (masses M).center (labels P) = M.center P := by
  simp only [Masses.center,total,labels]
  unfold masses
  module

lemma spread (M : Masses) (P : Triple3) :
    (masses M).spread (labels P) = M.spread P := by
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,labels,total]
  rw [norm_sub_rev P.2.1 P.2.2]
  unfold masses
  ring

lemma energy (M : Masses) (P Z : Triple3) :
    (masses M).energyOf (labels P) (labels Z) = M.energyOf P Z := by
  rw [Masses.energyOf,spread,Masses.energyOf]
  simp only [Masses.binding,labels]
  rw [norm_sub_rev P.2.1 P.2.2]
  unfold masses
  ring

lemma accel (M : Masses) (P : Triple3) :
    (masses M).accel (labels P) = labels (M.accel P) := by
  simp only [Masses.accel,masses,labels]
  rw [Ejection.Cycle.reverse_pair P.2.1 P.2.2]
  apply Prod.ext
  · dsimp only; module
  apply Prod.ext <;> dsimp only <;> module

lemma ordinary (P : Triple3) : Sundman.ordinary (labels P) ↔ Sundman.ordinary P := by
  rw [ordinary_edges,ordinary_edges]
  simp only [labels,sub_ne_zero]
  exact ⟨fun h => ⟨h.2.2.symm,h.2.1.symm,h.1.symm⟩,fun h => ⟨h.2.2.symm,h.2.1.symm,h.1.symm⟩⟩

lemma rate (h : HasDerivAt f Z t) : HasDerivAt (next f) (labels Z) t :=
  h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)

lemma reverse {g h k : ℝ → E} (i : Crossing (fun s => g s - h s) k t) :
    Crossing (fun s => h s - g s) k t := by
  obtain ⟨hi,d,hd,hl⟩ := i
  refine ⟨hi,-d,by rw [norm_neg,hd],?_⟩
  apply hl.neg.congr'
  filter_upwards with s
  simp only [unitEdge,←neg_sub (g s) (h s),norm_neg,smul_neg]

end Exchange

end Tidal.Isosceles

end ThreeBody.Space
