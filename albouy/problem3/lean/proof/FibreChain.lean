import FibreClosed
import FibreAdjoin

/-! Following a prime chain downward above the position algebra.
Every strict step releases at least one more velocity coordinate. -/
namespace Three.RealPhase.Fibre
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E}
   {P Q : Ideal Phase} {I : Finset Idx} {S : Subring Phase}

structure Chart (P : Ideal Phase) (I : Finset Idx) (S : Subring Phase) : Prop where
  coeff : ∀ a : domain, C a∈S
  var : ∀ i∈I, velocity i∈S
  disjoint : ∀ x∈S, x∈P → x=0

lemma initial (h : Horizontal P) : Chart P ∅ (C : domain →+* Phase).range := by
  refine ⟨fun a => ⟨a,rfl⟩,by simp,?_⟩
  rintro _ ⟨x,rfl⟩ a
  rw [show x=0 from Classical.byContradiction (fun b => h x b a),map_zero]

lemma Chart.add (h : Chart (RingHom.ker φ) I S) (d : Law Z)
    (b : ∀ a∈S, Z (φ a)=0) {i} (n : Z (φ (velocity i))≠0) :
    i∉I ∧ Chart (RingHom.ker φ) (insert i I) (next S (velocity i)) := by
  refine ⟨fun a => n (b _ (h.var i a)),fun a => next_le _ (h.coeff a),?_,
    add_free h.disjoint d b n⟩
  intro j w
  rcases Finset.mem_insert.mp w with rfl|v
  · exact mem_next _
  · exact next_le _ (h.var j v)

lemma coordinate (d : Law Z) (b : Fixes φ Z)
    (a : ∃ x, Z (φ x)≠0) : ∃ i, Z (φ (velocity i))≠0 := by
  by_contra! n
  obtain ⟨x,k⟩ := a
  exact k (determined (d.pre φ) (fun _ => b _) (fun _ => b _) n x)

lemma Chart.lift (h : Chart P I S) (q : Q.IsPrime) (w : Q<P) :
    ∃ i∉I, Chart Q (insert i I) (next S (velocity i)) := by
  classical
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (Q:Set Phase) ⊂ (P:Set Phase) from w)
  let B := Phase ⧸ Q
  let F := FractionRing B
  let π := Ideal.Quotient.mk Q
  let α := algebraMap B F
  let j := α.comp π
  have ia : Function.Injective α := IsFractionRing.injective B F
  let : CharZero F := charZero_into (j.comp sc)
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

end
end Three.RealPhase.Fibre
