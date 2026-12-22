import RadialRead
import Mathlib.Algebra.MvPolynomial.Expand

/-! The three squared distances take algebraically independent
values on every full joint level. A noncollinear point is forced
by their independence on any subset. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Symmetry Restriction

abbrev Clear {ι : Type} (P : Ideal Phase) (v : ι → Phase) := Three.Radial.Free sc P v
abbrev Full (m : Data) (h : ℝ) (ℓ : V ℝ) := equationsOf (m.shell h ℓ)

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {P : Ideal Phase}

lemma full_prime (m : Data) (h) (ℓ) : (Full m h ℓ).IsPrime :=
  (same_prime (Set.Subset.refl _)).mp (m.shell_real h ℓ).2.2.2.1

lemma full_height (m : Data) (h) (ℓ) : (Full m h ℓ).height=4 :=
  (cartesian_count (m:=m) (S:=m.shell h ℓ) shell_valid).symm.trans
    (m.shell_real h ℓ).2.2.2.2

lemma square_map : eval₂Hom sc side=embedQ.comp squared := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,squared,eval₂Hom_C,eval₂Hom_C];rfl
  intro e
  rw [RingHom.comp_apply,squared,eval₂Hom_X',eval₂Hom_X',side,RealPhase.square,map_dot]
  rfl

lemma sides_clear (m : Data) (h) (ℓ) : Clear (Full m h ℓ) side := by
  intro g k
  rw [square_map,RingHom.comp_apply,squared_eq] at k
  have t := m.shell_real h ℓ
  have z : doubled g=0 :=
    all_distances (Set.Subset.refl (m.shell h ℓ)) t.2.1
      (by rw [t.2.2.2.2];norm_num) _ (by
        intro r a
        rw [←read_sides a.1]
        exact k _ (Set.mem_image_of_mem _ a))
  apply expand_injective (by decide : 0<(2:ℕ))
  rw [map_zero]
  exact z

lemma sub {ι : Type} {v : ι → Phase} {x : Phase} (u : Clear P (cons x v)) : Clear P v := by
  intro f k
  let e := optionEquivLeft ℝ ι
  let g := e.symm (Polynomial.C f)
  have b : e g=Polynomial.C f := e.apply_symm_apply _
  have z : g=0 := u _ (by
    rw [encode,show optionEquivLeft ℝ ι g=_ from b,Polynomial.eval₂_C]
    exact k)
  rw [z,map_zero] at b
  exact Polynomial.C_injective (b.symm.trans (map_zero _).symm)

lemma point (s : S ⊆ m.shell h ℓ) (a : Clear (equationsOf S) side) :
    ∃ r∈S, Restriction.area r≠0 := by
  have n : ¬Shape.lengths S := by
    intro b
    apply Shape.criterion_lengths.mp b
    rintro _ ⟨f,rfl⟩ l
    have z : f=0 := a _ (by
      rw [square_map,RingHom.comp_apply]
      rw [Tilt.proj_eq (m:=m) (fun _ i => (s i).1)] at l
      exact l)
    rw [z,map_zero];exact Ideal.zero_mem _
  have d : (Xd ×₃ Yd) ⋆₃ (Xd ×₃ Yd)∉positionEquations S := by
    obtain ⟨r,k⟩ := Shape.pos_point n
    intro l
    have e := k.zero _ l
    rw [map_dot,map_cross] at e
    exact (norm_positive k.triangle).ne' e
  by_contra! t
  apply d
  intro r j
  have x : eval r.1.pair ∘ Xd=r.1.b-r.1.a := funext fun i => at_x _ i
  have y : eval r.1.pair ∘ Yd=r.1.c-r.1.b := funext fun i => at_y _ i
  rw [map_dot,map_cross,x,y,←area,t _ j,zero_dot]

lemma frame (s : S ⊆ m.shell h ℓ) (a : Clear (equationsOf S) side) :
    ∃ r, Shape.coords.Point (equationsOf S) (observe (relative r)) := by
  obtain ⟨r,k,w⟩ := point s a
  have v := (s k).1
  refine ⟨r,read_scalar v,fun _ b => Family.vanishes k b,?_⟩
  change (observe (relative r) ∘ Xcol) ×₃ (observe (relative r) ∘ Ycol)≠0
  rw [←map_cross,show Xcol ×₃ Ycol=normalXY from rfl,read_area v]
  exact w

#print axioms sides_clear
#print axioms frame
end
end Three.RealPhase.Data.Radial
