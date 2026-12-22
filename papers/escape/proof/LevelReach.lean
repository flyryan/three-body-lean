import HorizontalPrime

/-! Passage to the field of positions for the residual equation. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {m : Data} {c : ℝ} {P : Ideal Phase}

lemma cleared : Clears domain := clears_velocity chart domain_positions
  streaming.choose_spec.1 streaming.choose_spec.2

def square (m : Data) : Poly K := m.system.ang ⋆₃ m.system.ang

lemma embed_S (m : Data) : ι m.S=m.square := by rw [S,map_dot,m.embed_L];rfl

lemma embed_sc (r : ℝ) : ι (sc r)=C (constants r) := embed_line _

def productLevel (m : Data) (c : ℝ) : Poly K :=
  if c=0 then m.system.energy else m.system.energy*m.square-C (constants c)

lemma embed_residual (m : Data) (c : ℝ) : ι (m.residual c)=m.productLevel c := by
  unfold residual productLevel
  split
  · exact m.embed_H
  · rw [map_sub,map_mul,m.embed_H,m.embed_S,embed_sc]

def angleMap (m : Data) : Angles →+* Poly K :=
  eval₂Hom (C.comp constants) m.system.ang

lemma embed_angle (m : Data) (F : Angles) : ι (m.byAngle F)=m.angleMap F := by
  have e : ι.comp m.byAngle=m.angleMap := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,byAngle,eval₂Hom_C,embed_sc,angleMap,eval₂Hom_C];rfl
    · intro i
      rw [RingHom.comp_apply,byAngle,eval₂Hom_X',angleMap,eval₂Hom_X']
      exact congrFun m.embed_L i
  exact DFunLike.congr_fun e _

lemma Remaining.large (v : m.Remaining c P) : 2≤(reach cleared P).height := by
  obtain ⟨I,i,a,z⟩ := lower_prime (T:={m.residual c}) v.prime
    (by rw [v.height];simp) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v.level))
  have h : Horizontal I := fun r n q => v.horizontal r n (z.le q)
  have iq := reach_prime cleared i h
  have pq := reach_prime cleared v.prime v.horizontal
  have u : reach cleared I<reach cleared P := by
    apply lt_of_le_not_ge
    · rintro f ⟨b,q,y,n,e⟩
      exact ⟨b,q,z.le y,n,e⟩
    · intro t
      exact z.not_ge (fun _ hp => (reach_iff cleared i h).mp (t (reach_in cleared hp)))
  have b : (⊥:Ideal (Poly K))<reach cleared I := by
    apply bot_lt_iff_ne_bot.mpr
    intro eq
    have l := reach_in cleared (show m.residual c∈I from a (Ideal.subset_span (Set.mem_singleton _)))
    rw [eq,Ideal.mem_bot] at l
    exact emb_nz (m.residual_nonzero c) l
  have t := (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime b) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime u)
  rw [Ideal.height_bot,zero_add,show (1:ℕ∞)+1=2 by norm_num] at t
  exact t

structure Candidate (m : Data) (c : ℝ) (J : Ideal (Poly K)) : Prop where
  prime : J.IsPrime
  height : J.height=2
  stable (p : Poly K) : p∈J → m.system.flow p∈J
  level : m.productLevel c∈J
  free (F : Angles) : m.angleMap F∈J → F=0

theorem Remaining.lift (v : m.Remaining c P) : m.Candidate c (reach cleared P) := by
  have j := reach_prime cleared v.prime v.horizontal
  have k : (reach cleared P).comap ι=P :=
    Ideal.ext fun _ => reach_iff cleared v.prime v.horizontal
  refine ⟨j,?_,?_,?_,?_⟩
  · apply le_antisymm _ v.large
    simpa using clear_height cleared j 2 (by
      change ((reach cleared P).comap ι).height≤_
      rw [k,v.height];norm_num)
  · rintro f ⟨a,p,h,n,e⟩
    have q : ι (m.derivative p)∈reach cleared P := reach_in cleared (v.stable _ h)
    rw [m.derivative_emb,e,prodD m.system.flow_law] at q
    have mem : f∈reach cleared P := ⟨a,p,h,n,e⟩
    have s := (reach cleared P).sub_mem q
      ((reach cleared P).mul_mem_left (m.system.flow (C (a:K))) mem)
    rw [add_sub_cancel_left] at s
    exact clear_down j n s
  · rw [←embed_residual]
    exact reach_in cleared v.level
  · intro F b
    rw [←embed_angle] at b
    exact v.free F ((reach_iff cleared v.prime v.horizontal).mp b)

theorem candidate_orbits {h : ℝ} {ℓ : V ℝ} (l : ℓ≠0) (f : m.fifth h ℓ) :
    ∃ J, m.Candidate (h*(ℓ ⋆₃ ℓ)) J := by
  obtain ⟨_,v⟩ := reduce_orbits l f
  exact ⟨_,v.lift⟩

#print axioms Remaining.lift
#print axioms candidate_orbits
end
end Three.RealPhase.Data
