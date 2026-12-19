import RadialUnique
import RadialRoots

/-! A common exception depends only on the three squared lengths.
A nonzero area factor removes collinearity. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Restriction

def heron : SidePoly := 4*X .x*X .y-(X .z-X .x-X .y)^2
lemma heron_ne : heron≠0 := by
  intro n
  have t := congrArg (eval (fun _ => (1:ℝ))) n
  norm_num [heron] at t

lemma read_square (q) (e) : lengths2 q e=edgeAt q.pair e ⋆₃ edgeAt q.pair e := by
  rw [lengths2,pow_two,dist_sq,square_at]

lemma area_out (q) (b : eval (lengths2 q) heron≠0) :
    (q.b-q.a) ×₃ (q.c-q.b)≠0 := by
  intro t
  have k := cross_sq (q.b-q.a) (q.c-q.b)
  rw [t,zero_dot] at k
  apply b
  rw [heron,map_sub,map_mul,map_mul,map_ofNat,map_pow,map_sub,map_sub,
    eval_X,eval_X,eval_X,read_square,read_square,read_square,at_z,q.ex,q.ey,
    add_dot,dot_add,dot_add,dot_comm (q.c-q.b) (q.b-q.a)]
  linear_combination -4*k

lemma independent {S : Set Snapshot} (d : ¬Shape.lengths S) (f : SidePoly) (n : f≠0) :
    ∃ r∈S, eval (squares r) f≠0 := by
  by_contra! b
  apply d
  refine ⟨doubled f,?_,?_⟩
  · intro k
    apply n
    apply expand_injective (by decide : 0<(2:ℕ))
    rw [map_zero]
    exact k
  intro r i
  have z : (eval (dist r.1.pair)).comp doubled=eval (squares r) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,doubled,eval₂Hom_C,eval_C,eval_C]
    intro e
    rw [RingHom.comp_apply,doubled,eval₂Hom_X',map_pow,eval_X,eval_X];rfl
  exact (DFunLike.congr_fun z f).trans (b _ i)

def sideFinite (S : Set Snapshot) :=
  ∃ f : SidePoly, f≠0 ∧ (∃ r∈S, eval (squares r) f≠0) ∧
    ∀ x, eval x f≠0 → (allowed S x).Finite ∧
      ∀ q : Triple, lengths2 q=x → Set.Finite {v : Triple | (q,v)∈S}

theorem exceptional {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} (s : S ⊆ m.shell h ℓ)
    (d : ¬Shape.lengths S) (a : ∀ e, Relation (four e) S) : sideFinite S := by
  obtain ⟨f,n,w⟩ := side_list a
  have g := mul_ne_zero n heron_ne
  refine ⟨f*heron,g,independent d _ g,?_⟩
  intro x i
  rw [map_mul] at i
  have b := w x (left_ne_zero_of_mul i)
  refine ⟨b,?_⟩
  rintro q rfl
  have t := area_out q (right_ne_zero_of_mul i)
  apply b.of_injOn (f:=fun v => radial (q,v))
  · exact fun v k => ⟨(q,v),k,rfl,rfl⟩
  exact fun _ u _ v z => reconstruct (s u) (s v) t z

#print axioms exceptional
end
end Three.RealPhase.Data.Radial
