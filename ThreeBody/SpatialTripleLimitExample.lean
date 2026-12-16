module

public import ThreeBody.SpatialTripleLimitParabolic

/-! # An all-rational sequence of launch vectors with a common rational observation date -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release hiding gap
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {p r : ℝ}

theorem dated (hr : 0<r) (hl : r<1) :
    observe r ∈ Ioo (0:ℝ) (2/3) ∧ ∀ Q V D f,
      MaximalFlight (masses (9*√2) zero_range.pos) Q V D f →
      ‖Q-here‖≤r^4/160 → ‖V-speed 1 0‖≤7*r^4/80 →
      Icc 0 (observe r) ⊆ D ∧ (∀ u∈Icc 0 (observe r), Sundman.ordinary (f u)) ∧
      Edges (f (observe r)) (r^2) := by
  have hh : r^2<1 := by nlinarith only [hr,hl]
  obtain ⟨t,ht,hr',h⟩ := common zero_range (sq_pos_of_pos hr) hh
  obtain rfl := rational_date ht.interior.2 hr' hr
  refine ⟨by rw [←zero_date];exact ht.interior,?_⟩
  intro Q V D f H hQ hV
  obtain ⟨hi,hj,hk,_⟩ := h _ _ _ _ H (by linarith only [hQ]) (by linarith only [hV])
  exact ⟨hi,hj,hk⟩

theorem family (hr : 0<r) (hl : r<1) (hx : 0<x) (hm : x≤r^4/32)
    (H : MaximalFlight (masses (9*√2) zero_range.pos) here (shot x) D f) :
    Fixed (9*√2) zero_range.pos (shot x) ∧ Ici 0 ⊆ D ∧
      (∀ u∈Icc 0 (observe r), Sundman.ordinary (f u)) ∧
      Edges (f (observe r)) (r^2) := by
  have hh : |x|≤1/2 := by
    rw [abs_of_pos hx]
    exact hm.trans (by linarith only [pow_le_one₀ hr.le hl.le (n:=4)])
  have hd : ‖shot x-speed 1 0‖≤7*r^4/80 := by
    rw [←radial]
    refine (distance hh).trans ?_
    rw [abs_of_pos hx]
    linarith only [hm,hx]
  have hx' : β x≠0 := mt horizontal.mp hx.ne'
  exact ⟨fixed _ hh,complete zero_range.pos zero_range.high (circle _) hx' H,
    ((dated hr hl).2 _ _ _ _ H (by rw [sub_self,norm_zero]; positivity) hd).2⟩

/-- All three separations are between four and five millionths at
exactly 0.666666666. This motion has no triple collapse. -/
theorem million (H : MaximalFlight (masses (9*√2) zero_range.pos)
    here (shot (1/32000000000000)) D f) :
    Ici 0 ⊆ D ∧
      (∀ u∈Icc (0:ℝ) (666666666/1000000000), Sundman.ordinary (f u)) ∧
      Edges (f (666666666/1000000000)) (1/1000000) := by
  have h := family (r:=1/1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) H
  norm_num [observe] at h ⊢
  exact h.2

lemma unit_range : Range 1 := by
  refine ⟨one_pos,?_⟩
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg (2:ℝ)]

theorem rational_problem :
    ¬REPred (Collapse 1 one_pos) ∧
      (∀ c, Future 1 one_pos c ↔ ∃ n, Floors 1 one_pos c n) ∧
      ¬∃ b : Code → ℕ, Computable b ∧ ∀ c, Future 1 one_pos c → Reserve 1 one_pos c (b c) :=
  ⟨(limits one_pos unit_range.high).1,fun c => (equivalent unit_range c).1,
    no_reserve unit_range⟩

end TripleLimit
end ThreeBody.Space
