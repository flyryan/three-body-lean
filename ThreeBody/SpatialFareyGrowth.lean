module

public import ThreeBody.SpatialFareyBalance

/-! # Uniform upper bound and an asymptotically matching lower bound -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


lemma Possible.restrict (h : Possible G D ε) (hm : m≤D) : Possible G m ε := by
  obtain ⟨read,hr⟩ := h
  exact ⟨read,fun i hq hx => hr i (hq.trans hm) hx⟩

lemma lower (hd : 0<D) : (2*D).log2+1≤(solve D).1.bits := by
  obtain ⟨_,_,_,_,i⟩ := diagram
  let B := (solve D).1
  have hb : Box.Ready D _ B := ready hd i
  have hu := hb.u
  have hv := hb.v
  have hm := hb.done
  have hx : D≤B.u*B.v := by
    have ha := Nat.mul_le_mul_right (B.v-1) (show 1≤B.u from hu)
    rw [one_mul,Nat.mul_sub,Nat.mul_one] at ha
    have hn := Nat.le_mul_of_pos_right B.u hv
    omega
  change _≤(2*B.u*B.v).log2+1
  apply Nat.succ_le_succ
  rw [Nat.le_log2 (by positivity),mul_assoc]
  exact (Nat.log2_self_le (n:=2*D) (by positivity)).trans (Nat.mul_le_mul_left _ hx)

theorem arbitrary (hg : 0<G) (k : ℕ) : ∃ D, ¬ Possible G D (1/(2:ℝ)^k) := by
  refine ⟨2^k,?_⟩
  rw [sharp (by positivity) hg]
  have hl := lower (D:=2^k) (by positivity)
  have hx : k≤(2*2^k).log2 := (Nat.le_log2 (by positivity)).mpr
    (Nat.le_mul_of_pos_left _ (by decide))
  omega

/-- With denominator at most 2^m, 2m+2 places always suffice. For
arbitrarily large m even 2m-2 places are insufficient. -/
theorem hard (hg : 0<G) (k : ℕ) :
    ∃ m>k, ¬Possible G (2^m) (1/(2:ℝ)^(2*m-2)) := by
  obtain ⟨d,_,_,_,i⟩ := diagram
  obtain ⟨D,hD,B,z,hb⟩ := (ready (D:=2^k) (by positivity) i).larger_cap i
  have hp : 0<D := lt_trans (by positivity) hD
  have hm := (Nat.le_log2 hp.ne').mpr hD.le
  refine ⟨D.log2+1,by omega,?_⟩
  intro hw
  have he := hw.restrict (Nat.lt_log2_self (n:=D)).le
  have hl := (z.cost i hg).mp he
  have hu := z.u
  have hv := z.v
  rw [Box.bits,Nat.succ_le_iff,Nat.log2_lt (by positivity),
    show 2*(D.log2+1)-2=2*D.log2 by omega,mul_comm 2 D.log2,pow_mul] at hl
  exact hl.not_ge ((Nat.pow_le_pow_left (Nat.log2_self_le hp.ne') 2).trans hb)

theorem scale (hg : 0<G) :
    (∀ n, Possible G (2^n) (1/(2:ℝ)^(2*n+2))) ∧
    ∀ k, ∃ m>k, ¬Possible G (2^m) (1/(2:ℝ)^(2*m-2)) :=
  ⟨fun n => (sharp (by positivity) hg).mpr (cap (by positivity) le_rfl),hard hg⟩

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
