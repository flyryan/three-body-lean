module

public import ThreeBody.SpatialFareyBits

/-! # A bounded binary search with an exact test count -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


/-- Record the offsets actually probed. The initial endpoints are known to
give true and false respectively, with no monotonicity hypothesis. -/
def seek (test : ℕ → Bool) : ℕ → ℕ → ℕ × List ℕ
  | 0, j => (j,[])
  | n+1, j =>
    let mid := j+2^n
    let next := if test mid then mid else j
    let result := seek test n next
    (result.1,mid::result.2)

lemma probes (test : ℕ → Bool) (n j : ℕ) : (seek test n j).2.length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [seek,List.length_cons,ih]

lemma found (test : ℕ → Bool) (n j : ℕ) (hl : test j=true)
    (hr : test (j+2^n)=false) :
    test (seek test n j).1=true ∧ test ((seek test n j).1+1)=false := by
  induction n generalizing j with
  | zero => exact ⟨hl,hr⟩
  | succ n ih =>
    cases h : test (j+2^n) with
    | false =>
      simpa only [seek,h,Bool.false_eq_true,↓reduceIte] using ih j hl h
    | true =>
      rw [pow_succ,mul_two,←Nat.add_assoc] at hr
      simpa only [seek,h,↓reduceIte] using ih _ h hr

lemma place (test : ℕ → Bool) (n j : ℕ) :
    ∀ x∈(seek test n j).2, j≤x ∧ x<j+2^n := by
  induction n generalizing j with
  | zero => simp [seek]
  | succ n ih =>
    let m := j+2^n
    let k := if test m then m else j
    have hp := Nat.two_pow_pos n
    have he : j≤k ∧ k≤m := by unfold k m; split <;> omega
    rw [pow_succ,mul_two]
    intro x hx
    change x∈m::(seek test n k).2 at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · unfold m
      omega
    obtain ⟨hi,hj⟩ := ih k _ hx
    unfold m at he
    omega

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
