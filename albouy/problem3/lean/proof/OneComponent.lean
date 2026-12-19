import OrderedKinetic

/-! There is exactly one algebraic component of a joint energy and
angular vector level. In particular all of its minimal primes are
the same, even at exceptional parameter values. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable (m : Data) (h : ℝ) (ℓ : V ℝ)
def slicePoly := m.system.kin - C (m.system.potential+constants h)
lemma gen_H : ι (m.H-sc h)=m.slicePoly h := by
  rw [map_sub,m.embed_H,embed_sc,System.energy,slicePoly,map_add,sub_add_eq_sub_sub]
lemma gen_L (i) : ι (m.L i-sc (ℓ i))=m.system.ang i-C (constants (ℓ i)) := by
  rw [map_sub,embed_sc]
  exact congrArg (·-C (constants (ℓ i))) (congrFun m.embed_L i)

def reducedComponent (s : SectionL m.system.ang) :=
  (Ideal.span {s.project (constants ∘ ℓ) (m.slicePoly h)}).comap
    ((s.project (constants ∘ ℓ)).comp ι)

lemma reduced_prime (s : SectionL m.system.ang) : (m.reducedComponent h ℓ s).IsPrime := by
  obtain ⟨u⟩ := m.generic_forms
  have w : Prime (s.project (constants ∘ ℓ) (m.slicePoly h)) :=
    prime_section u s _ _ m.anisotropic
  have := (Ideal.span_singleton_prime w.ne_zero).mpr w
  exact Ideal.comap_isPrime _ _

lemma reduced_contains (s : SectionL m.system.ang) :
    m.joint h ℓ ≤ m.reducedComponent h ℓ s := by
  apply joint_le.mpr
  constructor
  · rw [reducedComponent,Ideal.mem_comap,RingHom.comp_apply,m.gen_H]
    exact Ideal.subset_span (Set.mem_singleton _)
  intro i
  rw [reducedComponent,Ideal.mem_comap,RingHom.comp_apply,m.gen_L,map_sub,s.hits,s.proj_C]
  simp

variable {m h ℓ} {P Q : Ideal Phase}
lemma reduced_unique (s : SectionL m.system.ang) (p : P∈(m.joint h ℓ).minimalPrimes) :
    P=m.reducedComponent h ℓ s := by
  have u := m.reduced_contains h ℓ s
  have w := m.reduced_prime h ℓ s
  have hr := (shell_horizontal p).2
  let J := reach cleared P
  let π := Ideal.Quotient.mk J
  have k (y : Phase) : π (ι y)=0 ↔ y∈P := Ideal.Quotient.eq_zero_iff_mem.trans
    (reach_iff cleared p.1.1 hr)
  obtain ⟨e,v⟩ := joint_le.mp p.1.2
  have a : π (m.slicePoly h)=0 := by rw [←m.gen_H];exact (k _).mpr e
  have l (i) : π (m.system.ang i)=π (C ((constants ∘ ℓ) i)) := by
    have b := (k _).mpr (v i)
    rw [m.gen_L,map_sub,sub_eq_zero] at b
    exact b
  have fix (x) : π (s.project (constants ∘ ℓ) x)=π x := DFunLike.congr_fun (s.agrees _ l) _
  suffices b : m.reducedComponent h ℓ s≤P from le_antisymm (p.2 ⟨w,u⟩ b) b
  intro y hy
  rw [reducedComponent,Ideal.mem_comap,RingHom.comp_apply,Ideal.mem_span_singleton] at hy
  obtain ⟨d,t⟩ := hy
  rw [←k,←fix,t,map_mul,fix,a,zero_mul]

theorem joint_unique (p : P∈(m.joint h ℓ).minimalPrimes) (q : Q∈(m.joint h ℓ).minimalPrimes) :
    P=Q := by
  obtain ⟨g⟩ := m.generic_forms
  obtain ⟨s⟩ := SectionL.exists_section g.angular g.onto
  exact (reduced_unique s p).trans (reduced_unique s q).symm

#print axioms joint_unique
end
end Three.RealPhase.Data
