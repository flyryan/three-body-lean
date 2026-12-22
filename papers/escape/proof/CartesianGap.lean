import CartesianHeight

/-! Real orbit statements using only twelve Cartesian polynomial variables.
The two triples of relative velocities come first, followed by the two
triples of relative positions. No distance symbol is present here. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial
def cartVars (r : Snapshot) : Idx ⊕ Idx → ℝ :=
  Sum.elim r.2.pair r.1.pair

def cartEquations (S : Set Snapshot) : Ideal CartesianRing where
  carrier := {f | ∀ r∈S, eval (cartVars r) f=0}
  zero_mem' := fun r _ => map_zero _
  add_mem' := fun {p q} hp hq r h => by rw [map_add,hp r h,hq r h,zero_add]
  smul_mem' := fun a p hp r h => by
    change eval (cartVars r) (a*p)=0
    rw [map_mul,hp r h,mul_zero]

lemma cart_iff {S : Set Snapshot} {p} :
    p∈cartEquations S ↔ ∀ r∈S, eval (cartVars r) p=0 := Iff.rfl

namespace Data
variable {m : Data} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ}

lemma read_cart (a : m.Valid r) :
    (observe (relative r)).comp cartIn=eval (cartVars r) := by
  have t : observe (relative r)=atState (r.1.admissible.mpr a.1) r.2.pair := sample_eq _ _
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,cart_c,eval_C,read_scalar a]
  rintro (i|i)
  · rw [RingHom.comp_apply,cart_v,eval_X,t,velocity,at_X];rfl
  · rw [RingHom.comp_apply,cart_q,eval_X,t,position,at_C,value_Q];rfl

lemma cart_comap (a : ∀ r∈S, m.Valid r) :
    cartEquations S=(equationsOf S).comap cartIn := by
  ext p
  rw [cart_iff,Ideal.mem_comap]
  constructor
  · rintro f _ ⟨r,k,rfl⟩
    exact (DFunLike.congr_fun (read_cart (a _ k)) p).trans (f _ k)
  · intro f r k
    exact (DFunLike.congr_fun (read_cart (a _ k)) p).symm.trans
      (f _ (Set.mem_image_of_mem _ k))

theorem cartesian_count (a : ∀ r∈S, m.Valid r) :
    (cartEquations S).height=(equationsOf S).height := by
  rw [cart_comap a,cart_height]

theorem cartesian_gap (a : ∀ r∈S, m.Valid r)
    (e : ∀ r∈S, m.energy r.1 r.2=h) (v : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (s : m.Persists S) :
    (cartEquations S).height=4 ∨ 6≤(cartEquations S).height := by
  rw [cartesian_count a]
  exact (orbit_gap a e v l s).imp And.left id

theorem cartesian_fifth_iff_zero (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (∃ S : Set Snapshot, (∀ r∈S, m.Valid r) ∧
      (∀ r∈S, m.energy r.1 r.2=h) ∧ (∀ r∈S, m.angular r.1 r.2=ℓ) ∧
      m.Persists S ∧ (cartEquations S).height=5) ↔ ℓ=0 := by
  rw [←m.fifth_orbits_iff_zero h ℓ]
  exact ⟨fun ⟨S,a,b,c,d,k⟩ => ⟨S,a,b,c,d,(cartesian_count a).symm.trans k⟩,
    fun ⟨S,a,b,c,d,k⟩ => ⟨S,a,b,c,d,(cartesian_count a).trans k⟩⟩

theorem cartesian_prime_fifth_iff_zero (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (∃ S : Set Snapshot, (∀ r∈S, m.Valid r) ∧
      (∀ r∈S, m.energy r.1 r.2=h) ∧ (∀ r∈S, m.angular r.1 r.2=ℓ) ∧
      m.Persists S ∧ (cartEquations S).IsPrime ∧ (cartEquations S).height=5) ↔ ℓ=0 := by
  constructor
  · rintro ⟨S,a,b,c,d,_,k⟩
    exact (m.cartesian_fifth_iff_zero h ℓ).mp ⟨S,a,b,c,d,k⟩
  · rintro rfl
    obtain ⟨S,t⟩ := m.axis_branch h
    have := t.component.1.1
    exact ⟨S,t.valid,t.energy,t.angular,t.persists,by rw [cart_comap t.valid];infer_instance,
      (cartesian_count t.valid).trans t.height⟩

#print axioms cartesian_count
#print axioms cartesian_gap
#print axioms cartesian_fifth_iff_zero
#print axioms cartesian_prime_fifth_iff_zero
end Data
end
end Three.RealPhase
