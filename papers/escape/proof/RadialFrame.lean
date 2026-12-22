import RadialOrdinary

/-! At height at least six, three freely rotating frame coordinates
leave room for at most three independent rotational invariants. With
one axis the corresponding upper limit is five. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry
variable {ι : Type} [Fintype ι] {v : ι → Phase} {P : Ideal Phase}
  {r : Phase →+* ℝ} {ℓ : V ℝ}

theorem three (p : Shape.coords.Point P r) (q : P.IsPrime)
    (all : ∀ w, Shape.coords.Action P Shape.ring (Shape.coords.c ∘ w))
    (k : 6≤P.height) (m : ∀ i, v i∈Shape.ring) (o : Ordinary v)
    (d : 4≤Fintype.card ι) : ¬Three.Radial.Free sc P v := by
  intro a
  let b := Shape.coords
  have fix {D : Phase → Phase} (z : ∀ f∈Shape.ring, D f=0) : Still D v := fun i => z _ (m i)
  let x := r ∘ b.x
  let y := r ∘ b.y
  let n := x ×₃ y
  let c := n ×₃ x
  have z : n≠0 := p.triangle
  have l : c≠0 := Trace.orthogonal_cross z p.first (cross_dot_l _ _)
  have u : x ×₃ n≠0 := Trace.orthogonal_cross p.first z
    (by rw [dot_comm];exact cross_dot_l _ _)
  obtain ⟨d₁,t₁,k₁⟩ := all (x ×₃ n)
  have m₁ : d₁ (b.read n b.x)∉P := by
    intro h
    have i := p.zero _ h
    rw [t₁.val b.hx p,p.vec,dot_comm,←dot_cycle] at i
    exact (norm_positive u).ne' i
  have a₁ := Three.Radial.moving q a t₁.law t₁.stable t₁.base (fix k₁) m₁
  obtain ⟨d₂,t₂,k₂⟩ := all n
  have m₂ : d₂ (b.read c b.x)∉P := by
    intro h
    have i := p.zero _ h
    rw [t₂.val b.hx p,p.vec] at i
    exact (norm_positive l).ne' i
  have c₂ : d₂ (b.read n b.x)=0 := by rw [t₂.der b.hx,dot_cycle,cross_self,zero_dot]
  have a₂ := Three.Radial.moving q a₁ t₂.law t₂.stable t₂.base ((fix k₂).more c₂) m₂
  obtain ⟨d₃,t₃,k₃⟩ := Gram.Coordinates.variable_axis all b.x
  have m₃ : d₃ (b.read n b.y)∉P := by
    intro h
    have i := p.zero _ h
    rw [t₃.val b.hy p] at i
    exact (norm_positive z).ne' i
  have c₃ (w) : d₃ (b.read w b.x)=0 := by rw [t₃.der b.hx,cross_self,dot_zero]
  have a₃ := Three.Radial.moving q a₂ t₃.law t₃.stable t₃.base
    (((fix k₃).more (c₃ n)).more (c₃ c)) m₃
  have z₃ := ((o.more (xcol.read n)).more (xcol.read c)).more (ycol.read n)
  exact seven q k z₃ (by simp only [Fintype.card_option];omega) a₃

theorem five (p : Shape.coords.Point P r) (q : P.IsPrime) (l : ℓ≠0)
    (act : Shape.coords.Action P Shape.ring (Shape.coords.c ∘ ℓ)) (k : 6≤P.height)
    (m : ∀ i, v i∈Shape.ring) (o : Ordinary v) (d : 6≤Fintype.card ι) :
    ¬Three.Radial.Free sc P v := by
  intro a
  obtain ⟨z,t,h⟩ := p.edge l
  obtain ⟨D,u,f⟩ := act
  let c := ℓ ×₃ (r ∘ z)
  have n : D (Shape.coords.read c z)∉P := by
    intro b
    have y := p.zero _ b
    rw [u.val t p,p.vec] at y
    exact (norm_positive h).ne' y
  have e := Three.Radial.moving q a u.law u.stable u.base (fun i => f _ (m i)) n
  have j : Ordinary z := by
    simp only [Shape.coords,columns,Set.mem_insert_iff,Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl|rfl
    · exact xcol
    · exact ycol
    · exact ucol
    exact wcol
  exact seven q k (o.more (j.read c)) (by rw [Fintype.card_option];omega) e

#print axioms three
#print axioms five
end
end Three.RealPhase.Data.Radial
