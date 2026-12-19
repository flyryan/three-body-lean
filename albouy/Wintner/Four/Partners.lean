module

public import Four.Spread

/-! On four labels the other two coefficients of the affine relation
detect all possible parallels to a chosen edge. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] {D : Derivation ℤ F F} {x y : V F}
  {a b c m : Label → F} {q : Row Label F} {i j k l : Label}

omit [Field F] in
theorem All.pair (h : All i j k l) (e : b j = b i)
    (f : b k ≠ b i) (g : b l ≠ b i) (v : b l ≠ b k)
    (r s : Label) (ne : r ≠ s) (eq : b s = b r) : (r=i ∧ s=j) ∨ (r=j ∧ s=i) := by
  have hr := h.cases r
  have hs := h.cases s
  grind only

theorem Depend.parallel_test (g : Depend D q c) (h : All i j k l)
    (t : Chart D q (q j-q i) y a b) (wide : ∃ z, b z ≠ b i)
    (p : c k ≠ 0) (r : c l ≠ 0) (n : c k + c l ≠ 0) : Lone q i j := by
  have eq := g.relative_coord t i
  have e := sub_eq_zero.mp t.base.2
  rw [h.sum] at eq
  simp only [sub_self,e,mul_zero,zero_add] at eq
  have both (v : b k = b i) (w : b l = b i) : False := by
    obtain ⟨z,hz⟩ := wide
    apply hz
    rcases h.cases z with z|z|z|z <;> rw [z] <;> assumption
  have f : b k ≠ b i := by
    intro bad
    rw [bad,sub_self,mul_zero,zero_add] at eq
    exact both bad (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left r))
  have z : b l ≠ b i := by
    intro bad
    rw [bad,sub_self,mul_zero,add_zero] at eq
    exact mul_ne_zero p (sub_ne_zero.mpr f) eq
  have k' : b l ≠ b k := by
    intro bad
    rw [bad,←add_mul] at eq
    exact mul_ne_zero n (sub_ne_zero.mpr f) eq
  exact fun u v ne he => h.pair e f z k' _ _ ne (sub_eq_zero.mp ((t.off u v).mp he))

variable [LinearOrder F] [IsStrictOrderedRing F] [Roots F]

def Partners (m c : Label → F) :=
  ∀ {i j k l}, All i j k l → c k ≠ 0 → c l ≠ 0 → c k+c l ≠ 0 → c i*m j=c j*m i

theorem Depend.partners (g : Depend D q c) (s : Flow D q m)
    (ch : Change D q) (t : Chart D q x y a b) (w : Wide q) :
    Partners m c := by
  intro i j k l h p r n
  obtain ⟨z,hz⟩ := w.third (s.apart j i h.ij.symm)
  obtain ⟨a',b',t',_⟩ := t.reframe hz
  have w' : ∃ t, b' t ≠ b' i :=
    ⟨z,fun e => hz ((t'.off i z).mpr (sub_eq_zero.mpr e))⟩
  exact g.lone_chart s ch t' (g.parallel_test h t' w' p r n)

end Four
