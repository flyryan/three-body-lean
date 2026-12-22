import BasicKinetic

/-! Polynomial positions with coefficients in the real kinetic cone.
Reversing the two polynomial layers permits normalization before
specializing the positions to a field. -/
namespace Three
noncomputable section
open MvPolynomial
namespace ConeChart
variable {E : Type} [Field E] (T : Poly ℝ)

abbrev Ring (T : Poly ℝ) := Poly (hypersurface T)
def scalar : ℝ →+* hypersurface T := (cut T).comp C
def position : Poly ℝ →+* Ring T := MvPolynomial.map (scalar T)
def flatten : Raw ℝ →+* Ring T := MvPolynomial.map (cut T)
def interchange : Raw ℝ →+* Ring T :=
  eval₂Hom (position T) (fun i => C (cut T (X i)))

lemma position_C (x) : position T (C x)=C (cut T (C x)) := map_C _ _
lemma position_X (i) : position T (X i)=X i := map_X _ _
lemma change_C (p : Poly ℝ) : interchange T (C p)=position T p := eval₂Hom_C _ _ _
lemma change_X (i) : interchange T (X i)=C (cut T (X i)) := eval₂Hom_X' _ _ _

lemma change_vel (p : Poly ℝ) : interchange T (MvPolynomial.map C p)=C (cut T p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C,change_C,position_C]
  | add p q h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X p i h => rw [map_mul,map_mul,h,map_X,change_X,map_mul,map_mul]

lemma change_surj : Function.Surjective (interchange T) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p,rfl⟩ := cut_onto T a
    exact ⟨_,change_vel T p⟩
  | add p q h k =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := k
    exact ⟨_,map_add (interchange T) x y⟩
  | mul_X p i h =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨x*C (X i),by rw [map_mul,change_C,position_X]⟩

lemma change_normal (s : Solvable T) (p : Ring T) :
    ∃ q : Raw ℝ, Short q ∧ interchange T q=p := by
  obtain ⟨x,rfl⟩ := change_surj T p
  obtain ⟨y,h,u,e⟩ := (s.map (C : ℝ →+* Poly ℝ)).reduce x
  have l := congrArg (interchange T) e
  rw [map_sub,map_mul,change_vel,cut_self,map_zero,zero_mul,sub_eq_zero] at l
  exact ⟨y,h,l.symm⟩

variable {T} {F : Poly E} (k : Poly ℝ →+* E)
    (h : MvPolynomial.map (k.comp C) T=F)

def extend (h : MvPolynomial.map (k.comp C) T=F) : hypersurface T →+* hypersurface F :=
  Ideal.Quotient.lift _ ((cut F).comp (MvPolynomial.map (k.comp C))) (by
    intro x v
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp v
    rw [RingHom.comp_apply,map_mul,h,map_mul,cut_self,zero_mul])

def realize (h : MvPolynomial.map (k.comp C) T=F) : Ring T →+* hypersurface F :=
  eval₂Hom (extend k h) (fun i => cut F (C (k (X i))))

lemma realize_C (p : Poly ℝ) :
    realize k h (C (cut T p))=cut F (MvPolynomial.map (k.comp C) p) :=
  eval₂Hom_C (extend k h) _ _
lemma realize_X (i : Idx) : realize k h (X i)=cut F (C (k (X i))) := eval₂Hom_X' _ _ _

lemma realize_position (p : Poly ℝ) : realize k h (position T p)=cut F (C (k p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [position_C,realize_C,map_C];rfl
  | add p q a b => rw [map_add,map_add,a,b,map_add,map_add,map_add]
  | mul_X p i a => rw [map_mul,map_mul,a,position_X,realize_X,map_mul,map_mul,map_mul]

lemma realize_change (p : Raw ℝ) :
    realize k h (interchange T p)=cut F (MvPolynomial.map k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [change_C,realize_position,map_C]
  | add p q a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul_X p i a => rw [map_mul,map_mul,a,change_X,realize_C,map_X,map_mul,map_X,map_mul]

lemma realize_zero (s : Solvable T) {p : Raw ℝ} (n : Short p)
    (z : realize k h (interchange T p)=0) : MvPolynomial.map k p=0 := by
  rw [realize_change] at z
  exact (n.map k).zero (h ▸ s.map (k.comp C)) (cut_zero.mp z)

theorem realize_injective (s : Solvable T) (a : Function.Injective k) :
    Function.Injective (realize k h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p z
  obtain ⟨x,b,rfl⟩ := change_normal T s p
  have x0 := (map_eq_zero_iff _ (MvPolynomial.map_injective k a)).mp (realize_zero k h s b z)
  rw [x0,map_zero]

#print axioms realize_injective
end ConeChart
end
end Three
