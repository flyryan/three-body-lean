module

public import ThreeBody.SpaceRarityPairFields

/-! # Rational linear independence at the sharp mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField

lemma rational_in (K : IntermediateField ℚ ℝ) (a : ℚ) : (a:ℝ) ∈ K := by
  simp

lemma separate {K : IntermediateField ℚ ℝ} {z a b : ℝ} (hz : z ∉ K)
    (ha : a ∈ K) (hb : b ∈ K) (he : a*z+b=0) : a=0 ∧ b=0 := by
  by_cases hf : a=0
  · simp [hf] at he
    exact ⟨hf,he⟩
  have hw : z=(-b)/a := (eq_div_iff hf).mpr (by linarith only [he])
  exact (hz (hw.symm ▸ K.div_mem (K.neg_mem hb) ha)).elim

/-- Rational weights on the heavy, lighter and remaining bodies, respectively. -/
structure Mix where
  a : ℚ
  b : ℚ
  c : ℚ

namespace Mix

variable {q x : ℝ} {m n : Mix}

def eval (m : Mix) (q x : ℝ) := m.a*q + m.b*x + m.c*(1-x)

def proportional (m n : Mix) :=
  ∃ u : ℚ, m.a = u*n.a ∧ m.b = u*n.b ∧ m.c = u*n.c

def nonzero (m : Mix) := m.a ≠ 0 ∨ m.b ≠ 0 ∨ m.c ≠ 0

lemma relation (h : Optimal q x) {a b c : ℚ} (he : (a:ℝ)*q + b*x + c*(1-x)=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hr := separate (outside h) (sub_mem (rational_in _ b) (rational_in _ c))
    (add_mem (mul_mem (rational_in _ a) (mem_adjoin_simple_self ℚ q)) (rational_in _ c))
    (by linarith only [he])
  have hs := separate (base_irrational h) (rational_in _ a) (rational_in _ c) hr.2
  have hb : (b:ℝ)=0 := by linarith only [hr.1,hs.2]
  exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hb, by exact_mod_cast hs.2⟩

lemma eval_ne (h : Optimal q x) (hm : m.nonzero) : m.eval q x ≠ 0 := by
  intro he
  obtain ⟨ha,hb,hc⟩ := relation h he
  rcases hm with hi|hi|hi
  · exact hi ha
  · exact hi hb
  · exact hi hc

lemma eval_mem {K : IntermediateField ℚ ℝ} (m : Mix) (hq : q ∈ K) (hx : x ∈ K) :
    m.eval q x ∈ K :=
  add_mem (add_mem (mul_mem (rational_in _ _) hq) (mul_mem (rational_in _ _) hx))
    (mul_mem (rational_in _ _) (sub_mem (one_mem _) hx))

lemma ratio_rat (h : Optimal q x) (hn : n.nonzero) :
    m.eval q x / n.eval q x ∈ (⊥ : IntermediateField ℚ ℝ) ↔ m.proportional n := by
  rw [IntermediateField.mem_bot]
  constructor
  · rintro ⟨u,hu⟩
    change (u:ℝ) = m.eval q x / n.eval q x at hu
    have he := (eq_div_iff (eval_ne h hn)).mp hu
    have hs := relation (a:=m.a-u*n.a) (b:=m.b-u*n.b) (c:=m.c-u*n.c) h (by
      push_cast
      unfold eval at he
      linarith only [he])
    exact ⟨u,sub_eq_zero.mp hs.1,sub_eq_zero.mp hs.2.1,sub_eq_zero.mp hs.2.2⟩
  rintro ⟨u,ha,hb,hc⟩
  refine ⟨u,(eq_div_iff (eval_ne h hn)).mpr ?_⟩
  change (u:ℝ) * n.eval q x = m.eval q x
  simp only [eval,ha,hb,hc,Rat.cast_mul]
  ring

end Mix
end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
