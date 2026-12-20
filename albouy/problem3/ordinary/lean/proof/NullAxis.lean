import LinearSlides

/-! A six-dimensional metric and three independent angular forms.
A horizontal null pair supplies the axis of the factoriality proof. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {T : Poly E} {L : V (Poly E)}

structure SpatialForms (T : Poly E) (L : V (Poly E)) where
  M : MetricSix E
  kinetic : Hom 2 T
  angular : WeightV 1 L
  metric (x : Vel E) : eval x T=M.B x x
  onto : Onto L

namespace SpatialForms
variable (d : SpatialForms T L)
def measure := linTriple L d.angular

lemma observe (x : Vel E) : d.measure x=eval x ∘ L := linTriple_apply _ _ _

lemma bilinear (x y : Vel E) (t : E) :
    eval (x+t • y) T=eval x T+2*d.M.B y x*t+eval y T*t^2 := by
  rw [d.metric,d.metric,d.metric,map_add,map_smul,smul_eq_mul,d.M.symm (x+t • y) x,
    d.M.symm (x+t • y) y,map_add,map_add,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,d.M.symm x y]
  ring

def normal (e : Vel E) : Vel E →ₗ[E] E := (2:E) • d.M.B e
def axis (e : Vel E) := asForm (d.normal e)

lemma normal_value (e x : Vel E) : d.normal e x=2*d.M.B e x := rfl
lemma axis_value (e x : Vel E) : eval x (d.axis e)=2*d.M.B e x :=
  asForm_eval _ _
lemma axis_weight (e : Vel E) : Hom 1 (d.axis e) := asForm_weight _

structure Null (e r : Vel E) : Prop where
  zero : d.M.B e e=0
  pair : 2*d.M.B e r=1
  along : d.measure e=0
  perp : d.measure r=0

lemma stays {w : Vel E} (j : d.measure w=0) (x : Vel E) (s : E) :
    eval (x+s • w) (L ⋆₃ L)=eval x (L ⋆₃ L) := by
  rw [map_dot,map_dot,←d.observe,←d.observe,map_add,map_smul,j,smul_zero,add_zero]

variable {d} {e r : Vel E}

lemma Null.axis_nonzero (k : d.Null e r) : d.axis e≠0 := by
  intro z
  have t := d.axis_value e r
  rw [z,map_zero,k.pair] at t
  exact zero_ne_one t

lemma Null.flat_zero [Infinite E] (k : d.Null e r) :
    flatten (d.axis e) r (d.axis e)=0 := by
  apply MvPolynomial.funext
  intro x
  rw [flatten,←RingHom.comp_apply,slide_comp]
  change slide (eval x) r (eval x (-(d.axis e))) (d.axis e)=eval x 0
  rw [map_zero,slide_at,map_neg,d.axis_value,d.axis_value,map_add,map_smul,smul_eq_mul]
  linear_combination -(2*d.M.B e x)*k.pair

lemma Null.flat_square [Infinite E] (k : d.Null e r) :
    flatten (d.axis e) r (L ⋆₃ L)=L ⋆₃ L :=
  slide_fixed (d.stays k.perp) _ _

lemma Null.flat_pair [CharZero E] (k : d.Null e r) :
    RegularPair (flatten (d.axis e) r T) (L ⋆₃ L) := by
  apply RegularPair.of_onto (flat_hom (d.axis_weight e) d.kinetic _) _ d.onto d.angular
  intro c
  apply d.M.wide (d.normal e) r k.pair _ c
  intro x h
  rw [map_sub,flat_at (show eval x (d.axis e)=0 by rw [d.axis_value];exact h),
    d.metric,eval_C]

lemma Null.translation [Infinite E] (k : d.Null e r)
    {A : Type} [CommRing A] (f : Poly E →+* A) (u : A) :
    slide f e u T=f T+f (d.axis e)*u := by
  apply slide_universal
  intro x t
  rw [d.bilinear,d.axis_value,d.metric e,k.zero,zero_mul,add_zero]

lemma Null.steady [Infinite E] (k : d.Null e r)
    {A : Type} [CommRing A] (f : Poly E →+* A) (u : A) (c : E) :
    slide f e u (divisorForm (L ⋆₃ L) c)=f (divisorForm (L ⋆₃ L) c) := by
  unfold divisorForm
  split
  · rw [map_one,map_one]
  · exact slide_fixed (d.stays k.along) _ _

lemma Null.still [Infinite E] (k : d.Null e r)
    {A : Type} [CommRing A] (f : Poly E →+* A) (u : A) :
    slide f e u (d.axis e)=f (d.axis e) := by
  apply slide_fixed
  intro x t
  rw [d.axis_value,d.axis_value,map_add,map_smul,k.zero,smul_zero,add_zero]

lemma regular [CharZero E] (f : SpatialForms T L) : RegularPair T (L ⋆₃ L) := by
  apply RegularPair.of_onto f.kinetic _ f.onto f.angular
  intro c
  let i : Idx := .inl 0
  let b : Vel E →ₗ[E] E := LinearMap.proj i
  apply f.M.wide b (dvect E i) (by change dvect E i i=1;simp [dvect]) _ c
  intro x _
  rw [map_sub,eval_C,f.metric]

theorem Null.slide_rule [CharZero E] (k : d.Null e r) (g c : E) :
    Sliding (surface T (L ⋆₃ L) g c) (d.axis e) (divisorForm (L ⋆₃ L) c) e := by
  refine ⟨d.regular.prime_surface g c,?_,surface_unit ..,?_,?_⟩
  · apply axis_prime k.flat_zero (flat_mod _ _)
      (axis_nz (d.regular.dominant g c).1 (d.axis_weight e) k.axis_nonzero)
    have hd : flatten (d.axis e) r (divisorForm (L ⋆₃ L) c)=divisorForm (L ⋆₃ L) c := by
      unfold divisorForm
      split
      · exact map_one _
      · exact k.flat_square
    rw [surface,map_sub,map_mul,map_sub,flat_C,flat_C,hd]
    exact k.flat_pair.prime_surface g c
  · intro A _ f t
    rw [map_mul,k.still,k.steady,map_mul]
  · intro A _ f t
    rw [surface,map_sub,map_mul,map_sub,k.translation,slide_C,slide_C,k.steady,
      map_sub,map_mul,map_sub,map_mul]
    ring

theorem Null.factorial [CharZero E] (k : d.Null e r) (g c : E) :
    UniqueFactorizationMonoid (hypersurface (surface T (L ⋆₃ L) g c)) :=
  (k.slide_rule g c).factorial

#print axioms Null.factorial
end SpatialForms
end
end Three
