module

public import ThreeBody.SpatialRoundingExample

/-! # No success up to a given place confines both inputs to one dyadic cell -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

lemma contained (hl : 56≤l) (hr : r≤57)
    (hh : ∀ i<n, ¬nearest (2^i) l<nearest (2^i) r) :
    ∃ t : ℕ, (t:ℚ)≤2^n*l ∧ 2^n*r≤(t:ℚ)+1 := by
  induction n with
  | zero =>
    refine ⟨56,?_,?_⟩
    · simpa using hl
    norm_num
    exact hr
  | succ n ih =>
    obtain ⟨t,ht,hu⟩ := ih (fun i h => hh i (h.trans (Nat.lt_succ_self n)))
    by_cases hx : 2*(2:ℚ)^n*l<2*t+1
    · have hy : 2*(2:ℚ)^n*r<2*t+1 := by
        by_contra! he
        exact hh n (Nat.lt_succ_self n) (split_at (j:=t) (by linarith only [hl])
          (by push_cast;exact hx) (by push_cast;exact he))
      refine ⟨2*t,?_,?_⟩ <;> push_cast <;> rw [pow_succ] <;> linarith only [ht,hy]
    refine ⟨2*t+1,?_,?_⟩ <;> push_cast <;> rw [pow_succ] <;> linarith only [hu,hx]

lemma within (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    56≤B.left ∧ B.right≤57 := by
  have hd := ht.u.trans_le ht.u_bound
  have hs := (Cut.Farey.initial h hd).1
  constructor
  · refine (ht.smaller (q:=56) (by simpa using (show 1≤D from hd))).mp ?_
    simpa [Cut.Farey.start,Box.left] using hs.lo
  refine (ht.larger (q:=57) (by simpa using (show 1≤D from hd))).mp ?_
  simpa [Cut.Farey.start,Box.right] using hs.hi

lemma first_limit (h : Diagram δ α β γ) (ht : Box.Ready D δ B) :
    2^(profile B).1 ≤ B.u*B.v := by
  have hw : ∀ i<(profile B).1, ¬nearest (2^i) B.left<nearest (2^i) B.right := by
    intro i hi ha
    exact hi.not_ge (least (B:=B) ha (Nat.zero_le i))
  obtain ⟨hl,hr⟩ := within h ht
  obtain ⟨t,hu,hv⟩ := contained hl hr hw
  have hh : (2:ℚ)^(profile B).1*(B.right-B.left)≤1 := by linarith only [hu,hv]
  have hx := (Rat.cast_le (K:=ℝ)).mpr hh
  push_cast at hx
  rw [ht.toUnit.width,←div_eq_mul_one_div] at hx
  have ht₁ := ht.u
  have ht₂ := ht.v
  rw [div_le_iff₀ (by positivity),one_mul] at hx
  exact_mod_cast hx

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
