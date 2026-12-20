import Transverse
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Successive transverse changes of the classical constants. At each
step the larger prime loses at least one unit of height. Strict inclusion
of the two primes and agreement on the classical integrals survive. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial

variable {m : Data} {P J : Ideal Phase} {n : ℕ}

/-- A potential extra invariant equation. The larger prime cuts a
strictly smaller variety but imposes the same relations on H and L. -/
structure Extra (m : Data) (n : ℕ) (P J : Ideal Phase) : Prop where
  prime : P.IsPrime
  base : J.IsPrime
  sub : J<P
  height : P.height ≤ ↑(n+1)
  stable : m.Invariant P
  same : Agrees m.relation.range P J

structure Change (m : Data) (D : Phase → Phase) : Prop where
  law : Law D
  bracket : ∃ c, ∀ a, D (m.derivative a)=m.derivative (D a)+c*m.derivative a
  classical : ∀ x∈m.relation.range, D x∈m.relation.range

theorem Extra.impossible (h : m.Extra 0 P J) : False := by
  let := h.prime
  have smaller (I) (p : Ideal.IsPrime (I:Ideal Phase)) (lt : I<P) : I=⊥ := by
    have u := Ideal.height_le_iff.mp h.height I p lt
    apply Ideal.height_eq_zero_iff_eq_bot.mp
    exact Order.lt_one_iff.mp (by simpa using u)
  have div : Divisor P := by
    refine ⟨h.prime,?_,?_⟩
    · obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (J:Set Phase) ⊂ (P:Set Phase) from h.sub)
      exact ⟨x,hx,fun z => nx (by rw [z];exact J.zero_mem)⟩
    · rintro I p ⟨x,hx,nx⟩ le
      by_contra bad
      rw [smaller I p (lt_of_le_not_ge le bad)] at hx
      exact nx (Ideal.mem_bot.mp hx)
  obtain ⟨F,_,nf,u,_⟩ := m.consequence div h.stable
  have k := h.same _ ⟨F,rfl⟩ u
  rw [smaller J h.base h.sub] at k
  exact nf (Ideal.mem_bot.mp k)

theorem Extra.lower (h : m.Extra (n+1) P J) {D} (d : m.Change D)
    (tr : Transverse D J) {g} (a : g∈J) (b : D g∉P) :
    m.Extra n (core d.law P) (core d.law J) := by
  let u := m.relation.comp C
  obtain ⟨c,v⟩ := d.bracket
  refine ⟨core_prime u d.law h.prime,core_prime u d.law h.base,strict u d.law h.base h.sub tr,
    ?_,preserve d.law h.stable v,agrees_core d.law h.same d.classical⟩
  let := h.prime
  have e := Ideal.height_le_iff.mp h.height _ (core_prime u d.law h.prime)
    (proper_core d.law (h.sub.le a) b)
  rw [Nat.cast_add,Nat.cast_one] at e
  exact (ENat.lt_add_one_iff (by simp)).mp e

/-- A convenient form with an explicit derivative equality at the cut. -/
theorem Extra.cut (h : m.Extra (n+1) P J) {D} (d : m.Change D)
    (tr : Transverse D J) {g t} (a : g∈J) (b : t∉P) (e : D g=t) :
    m.Extra n (core d.law P) (core d.law J) :=
  h.lower d tr a (by rwa [e])

#print axioms Extra.impossible
#print axioms Extra.lower
end
end Three.RealPhase.Data
