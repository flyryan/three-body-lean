import Rates

/-! The simultaneous laws of change of energy and angular momentum. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
structure Transformation (m : Data) (δ : ℝ → ℝ) (α s t : ℝ) (a : V ℝ) (D : Phase → Phase) :
    Prop where
  param : m.Parameters δ α s t
  action : Similar δ (sc s) (sc t) (sc ∘ a) D

def S (m : Data) := m.L ⋆₃ m.L

namespace Transformation
variable {m : Data} {δ : ℝ → ℝ} {α s t : ℝ} {a : V ℝ} {D : Phase → Phase}
  (k : m.Transformation δ α s t a D)

lemma exists_action (p : m.Parameters δ α s t) (a : V ℝ) :
    ∃ D, m.Transformation δ α s t a D := by
  obtain ⟨D,h⟩ := similar_exists p.law (sc s) (sc t) (sc ∘ a)
  exact ⟨D,p,h⟩
include k
lemma law : Law D := k.action.law
lemma P₁ : Moves D (sc (α+t)) (sc ∘ a) m.P₁ := by
  have i := (k.action.scale (k.param.j.add k.param.law k.param.k)).to_vector k.law (k.action.moves_v .x)
  have j := (k.action.scale k.param.j).to_vector k.law (k.action.moves_v .y)
  have u := (k.action.scale k.param.det_inv).to_vector k.law (i.add k.law j)
  exact u.shift (by rw [←map_add,←map_add];congr 1;ring)
lemma P₂ : Moves D (sc (α+t)) (sc ∘ a) m.P₂ := by
  have i := (k.action.scale k.param.j).to_vector k.law (k.action.moves_v .x)
  have j := (k.action.scale (k.param.i.add k.param.law k.param.j)).to_vector k.law (k.action.moves_v .y)
  have u := (k.action.scale k.param.det_inv).to_vector k.law (i.add k.law j)
  exact u.shift (by rw [←map_add,←map_add];congr 1;ring)

lemma L : Moves D (sc (α+s+t)) (sc ∘ a) m.L := by
  have x := (k.action.moves_q .x).wedge k.law k.P₁
  have y := (k.action.moves_q .y).wedge k.law k.P₂
  exact (x.add k.law y).shift (by rw [←map_add];congr 1;ring)
lemma S : Rate D (sc (2*(α+s+t))) m.S := by
  have e : Rate D (sc (α+s+t)+sc (α+s+t)) m.S := k.L.dot k.law k.L
  exact e.shift (by rw [two_mul,←map_add])

lemma T : Rate D (sc (α+2*t)) m.T := by
  have x : Rate D (sc t+sc (α+t)) _ := (k.action.moves_v .x).dot k.law k.P₁
  have y : Rate D (sc t+sc (α+t)) _ := (k.action.moves_v .y).dot k.law k.P₂
  have c : Rate δ 0 (2:ℝ)⁻¹ := by
    have v : Rate δ 0 (2:ℝ) := by rw [Rate,zero_mul,dif_two k.param.law]
    exact (v.inverse k.param.law (by norm_num)).shift neg_zero
  have w := (k.action.scale c).prod k.law (x.add k.law y)
  exact w.shift (by rw [←map_add,←map_add];congr 1;ring)

lemma term (e) : Rate D (sc (α+2*t)) (C (m.term e)) := by
  rw [Data.term,map_mul]
  exact ((k.action.scale (k.param.coupling e)).prod k.law (k.action.inverse e)).shift
    (by rw [←map_neg,←map_add];congr 1;ring)
lemma U : Rate D (sc (α+2*t)) m.U := by
  rw [Data.U,map_add (C : domain →+* Phase),map_add (C : domain →+* Phase)]
  exact ((k.term .x).add k.law (k.term .y)).add k.law (k.term .z)
lemma H : Rate D (sc (α+2*t)) m.H := k.T.sub k.law k.U
lemma HS : Rate D (sc (3*α+2*(s+2*t))) (m.H*m.S) :=
  (k.H.prod k.law k.S).shift (by rw [←map_add];congr 1;ring)
end Transformation
end
end Three.RealPhase.Data
