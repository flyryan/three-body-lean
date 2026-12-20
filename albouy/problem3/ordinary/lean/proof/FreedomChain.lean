import FreedomAdjoin

/-! Two algebraically independent rate coordinates would force
generic velocity height at most four. -/
namespace Three.RealPhase.Data.Freedom.Across
noncomputable section
open MvPolynomial
variable {B : Type} [CommRing B] [IsDomain B] [CharZero B]
  {E : Type} [Field E] {φ : Poly B →+* E} {Z : E → E}
  {P Q : Ideal (Poly B)} {I : Finset Idx} {S : Subring (Poly B)}

structure Chart (P : Ideal (Poly B)) (I : Finset Idx) (S : Subring (Poly B)) : Prop where
  coeff : ∀ a : B, C a∈S
  var : ∀ i∈I, X i∈S
  disjoint : ∀ x∈S, x∈P → x=0

lemma Chart.add (h : Chart (RingHom.ker φ) I S) (d : Law Z)
    (b : ∀ a∈S, Z (φ a)=0) {i} (n : Z (φ (X i))≠0) :
    i∉I ∧ Chart (RingHom.ker φ) (insert i I) (more S (X i)) := by
  refine ⟨fun a => n (b _ (h.var i a)),fun a => next_le _ (h.coeff a),?_,
    add_free h.disjoint d b n⟩
  intro j w
  rcases Finset.mem_insert.mp w with rfl|v
  · exact mem_next _
  · exact next_le _ (h.var j v)


omit [IsDomain B] [CharZero B] in
lemma coordinate (d : Law Z) (b : ∀ a, Z (φ (C a))=0)
    (a : ∃ x, Z (φ x)≠0) : ∃ i, Z (φ (X i))≠0 := by
  by_contra! n
  obtain ⟨x,k⟩ := a
  apply k
  clear k
  induction x using MvPolynomial.induction_on with
  | C r => exact b r
  | add p q h k => rw [map_add,d.add,h,k,zero_add]
  | mul_X p i h => rw [map_mul,prodD d,h,n,zero_mul,mul_zero,zero_add]

variable (ρ : ℝ →+* B)
include ρ
lemma Chart.lift (h : Chart P I S) (q : Q.IsPrime) (w : Q<P) :
    ∃ i∉I, Chart Q (insert i I) (more S (X i)) := by
  classical
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (Q:Set (Poly B)) ⊂ (P:Set (Poly B)) from w)
  let U := (Poly B) ⧸ Q
  let F := FractionRing U
  let π := Ideal.Quotient.mk Q
  let α := algebraMap U F
  let j := α.comp π
  have ia : Function.Injective α := IsFractionRing.injective U F
  let : CharZero F := charZero_into ((j.comp C).comp ρ)
  have k : RingHom.ker j=Q := by
    ext a
    rw [RingHom.mem_ker,show j a=α (π a) from rfl,map_eq_zero_iff α ia]
    exact Ideal.Quotient.eq_zero_iff_mem
  have nz : π x≠0 := fun e => nx (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have fr : ∀ b∈S.map π, π x∣b → b=0 := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,r⟩
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective b
    change π a=π x*π t at r
    have m : a-x*t∈Q := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π (a-x*t)=0
      rw [map_sub,map_mul,r,sub_self])
    have va : a∈P := by simpa using P.add_mem (w.le m) (P.mul_mem_right t hx)
    rw [h.disjoint a ha va,map_zero]
  obtain ⟨D,d,z,e⟩ := separate α ia _ (π x) (π x) nz (dvd_refl _) fr
  have b (a) (t : a∈S) : D (j a)=0 := z _ ⟨a,t,rfl⟩
  obtain ⟨i,l⟩ := coordinate (φ:=j) d (fun a => b _ (h.coeff a))
    ⟨x,ne_of_eq_of_ne e one_ne_zero⟩
  have c : Chart (RingHom.ker j) I S :=
    ⟨h.coeff,h.var,fun a r u => h.disjoint _ r (w.le (k ▸ u))⟩
  exact ⟨i,by rw [←k];exact c.add d b l⟩
lemma Chart.bound (h : Chart P I S) (p : P.IsPrime) :
    P.height ≤ ↑(6-I.card) := by
  induction z : 6-I.card using Nat.strong_induction_on generalizing P I S with
  | ind n ih =>
    apply Ideal.height_le_iff.mpr
    intro Q q w
    obtain ⟨i,b,t⟩ := h.lift ρ q w
    have k : (insert i I).card≤6 := by
      simpa [Idx] using Finset.card_le_univ (insert i I)
    have d : 6-(insert i I).card<n := by
      rw [Finset.card_insert_of_notMem b] at k ⊢
      omega
    exact (ih _ d t q rfl).trans_lt (Nat.cast_lt.mpr d)


end
end Three.RealPhase.Data.Freedom.Across
