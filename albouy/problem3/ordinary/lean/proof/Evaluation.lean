import Presentation

/-! Evaluation at all genuine, collision-free real points. Pointwise
identities here are faithful, even though we always use positive lengths. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial Filter

def Apart (q : Point) := ∀ e, dist q e≠0

lemma regular_generic : ∀ᶠ q in (U : Filter Point), Apart q := by
  have h (e) : ∀ᶠ q in (U : Filter Point), dist q e≠0 := by
    refine (large (nz_square e)).mono fun q u => ?_
    rw [←dist_sq] at u
    exact left_ne_zero_of_mul u
  exact ((h .x).and ((h .y).and (h .z))).mono fun _ ⟨a,b,c⟩ e => by cases e <;> assumption

variable {q : Point} (h : Apart q)
def lengths (e : Edge) : ℝˣ := Units.mk0 (dist q e) (h e)

include h in
lemma has_eval : ∃! φ : domain →+* ℝ,
    (∀ p, φ (pos p)=eval q p) ∧ ∀ e, φ (ρ e)=dist q e :=
  universal (eval q) (lengths h) (dist_sq q)

def value : domain →+* ℝ := (has_eval h).exists.choose
lemma value_pos (p) : value h (pos p)=eval q p := (has_eval h).exists.choose_spec.1 p
lemma value_ρ (e) : value h (ρ e)=dist q e := (has_eval h).exists.choose_spec.2 e
lemma value_inv (e) : value h (recip e)=(dist q e)⁻¹ := by
  apply mul_left_cancel₀ (h e)
  rw [mul_inv_cancel₀ (h e),←value_ρ h,←map_mul,ρ_recip,map_one]
lemma value_line (r) : value h (line r)=r := by rw [line,value_pos,eval_C]
lemma value_Q (i) : value h (Q i)=q i := by rw [Q,value_pos,eval_X]

def atState (v : Point) : Phase →+* ℝ := eval₂Hom (value h) v
lemma at_C (v : Point) (b : domain) : atState h v (C b)=value h b := eval₂Hom_C _ _ _
lemma at_X (v : Point) (i : Idx) : atState h v (X i)=v i := eval₂Hom_X' _ _ _

open Classical in
def pick (q : Point) : domain →+* ℝ :=
  if h : Apart q then value h else value regular_generic.exists.choose_spec
lemma pick_eq : pick q=value h := by rw [pick,dite_eq_left h]

def reading : domain →+* (Point → ℝ) where
  toFun b q := pick q b
  map_add' a b := funext fun _ => map_add _ a b
  map_mul' a b := funext fun _ => map_mul _ a b
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _

lemma generic_reading (b : domain) : realize (reading b)=b.val.val := by
  apply induction_domain (B:=(realize.comp reading).eqLocus (field.subtype.comp domain.subtype))
  · intro p
    change realize (fun q => pick q (pos p))=realize (fun q => eval q p)
    exact realize_eq.mpr (regular_generic.mono fun x hx => by rw [pick_eq hx,value_pos])
  · intro e
    change realize (fun q => pick q (ρ e))=realize (fun q => dist q e)
    exact realize_eq.mpr (regular_generic.mono fun x hx => by rw [pick_eq hx,value_ρ])
  · intro e
    let f := realize.comp reading
    let g := field.subtype.comp domain.subtype
    have eq : f (ρ e)=g (ρ e) := realize_eq.mpr (show ∀ᶠ q in (U : Filter Point),
        pick q (ρ e)=dist q e from regular_generic.mono fun x hx => by rw [pick_eq hx,value_ρ])
    change f (recip e)=g (recip e)
    apply ((lengthUnit e).isUnit.map f).mul_left_cancel
    change f (ρ e)*_=f (ρ e)*_
    rw [←map_mul,ρ_recip,map_one,eq,←map_mul,ρ_recip,map_one]

lemma faithful (a b : domain) (eq : ∀ q (h : Apart q), value h a=value h b) : a=b := by
  apply Subtype.ext
  apply Subtype.ext
  rw [←generic_reading,←generic_reading]
  apply realize_eq.mpr
  exact regular_generic.mono fun q h => by
    change pick q a=pick q b
    rw [pick_eq h,eq q h]

theorem faithful_phase (a b : Phase)
    (eq : ∀ q (h : Apart q) v, atState h v a=atState h v b) : a=b := by
  apply MvPolynomial.ext
  intro d
  apply faithful
  intro q h
  rw [←coeff_map,←coeff_map]
  suffices MvPolynomial.map (value h) a=MvPolynomial.map (value h) b by rw [this]
  apply MvPolynomial.funext
  intro v
  rw [eval_map,eval_map]
  exact eq q h v

#print axioms faithful_phase
end
end Three.RealPhase
