module

public import ThreeBody.SpatialFareyGrowth

/-! # Reading all lower precisions cannot improve the worst-case budget -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


/-- Accuracy is promised at each request. The answers even become exact
after a finite but unspecified index. -/
structure Sensor (q : ℚ) (X : ℕ → ℚ) : Prop where
  close : ∀ k, |X k-q|≤1/(2:ℚ)^k
  stable : ∃ j, ∀ k≥j, X k=q

/-- Any postprocessing that depends only on the replies up through n. -/
def Budget (G : ℝ) (D n : ℕ) :=
  ∃ F : (ℕ → ℚ) → ℕ,
    (∀ X Y, (∀ k≤n, X k=Y k) → F X=F Y) ∧
    ∀ {q M X}, Input G q M → q.den≤D → Sensor q X → price M (F X)

def hold (n : ℕ) (p q : ℚ) (k : ℕ) := if k≤n then p else q

lemma sensor (h : |p-q|≤1/(2:ℚ)^n) : Sensor q (hold n p q) := by
  refine ⟨fun k => ?_,n+1,fun j hj => ite_eq_right (by omega)⟩
  unfold hold
  split
  · rename_i hk
    exact h.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk))
  rw [sub_self,abs_zero]
  positivity

lemma same (F : (ℕ → ℚ) → ℕ)
    (hf : ∀ X Y, (∀ k≤n, X k=Y k) → F X=F Y) (x p q : ℚ) :
    F (hold n x p)=F (hold n x q) := by
  apply hf
  intro k hk
  simp [hold,hk]

namespace Box
variable {B : Box}

lemma Bracket.both (h : Bracket D d B) (hn : n<B.bits) :
    Sensor B.left (hold n B.middle B.left) ∧
    Sensor B.right (hold n B.middle B.right) := by
  have hv := le_of_not_gt (mt h.toUnit.bits_iff.mp hn.not_ge)
  rw [h.toUnit.radius] at hv
  have hy : (B.right-B.left)/2 ≤ 1/(2:ℚ)^n := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using hv
  have ho := h.toUnit.ordered
  constructor <;> apply sensor <;> rw [middle,abs_le] <;> constructor <;> linarith only [hy,ho]

theorem Ready.budget (h : Ready D d B) (i : Diagram d a b c) (hg : 0<G) :
    Budget G D n ↔ B.bits≤n := by
  constructor
  · rintro ⟨F,ha,hF⟩
    by_contra! hn
    obtain ⟨⟨M,hM,h₁⟩,⟨N,hN,h₂⟩⟩ := h.toBracket.inputs hg
    obtain ⟨hu,hv⟩ := h.toBracket.both hn
    have hm := unique_order (hF hM h₁ hu) ((i.rational hM.shape.1 hM.shape.2).1.mpr h.lo)
    have hk := unique_order (hF hN h₂ hv) ((hN.exact i).mpr h.hi)
    have he := same F ha B.middle B.left B.right
    omega
  intro hn
  exact ⟨fun X => B.read (X n),fun _ _ he => congrArg B.read (he n le_rfl),
    fun hM hq hX => h.read_ok i hM hq hn (hX.close n)⟩

end Box

theorem all_replies (hd : 0<D) (hg : 0<G) :
    Budget G D n ↔ Possible G D (1/(2:ℝ)^n) := by
  obtain ⟨_,_,_,_,i⟩ := diagram
  exact ((ready hd i).budget i hg).trans (sharp hd hg).symm

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
