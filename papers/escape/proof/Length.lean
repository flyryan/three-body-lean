import Polylines

/-! Differential identities for a squared length on a straight line. -/
namespace Three
noncomputable section
open MvPolynomial
section basic
variable {A : Type*} [CommRing A] {D : A → A}

lemma dif_dot (d : Law D) (x y : V A) :
    D (x ⋆₃ y)=(D ∘ x) ⋆₃ y+x ⋆₃ (D ∘ y) := by
  simp only [dot3,Function.comp_apply,d.add,prodD d]
  ring

lemma dif_cross (d : Law D) (x y : V A) :
    D ∘ (x ×₃ y)=((D ∘ x) ×₃ y)+(x ×₃ (D ∘ y)) := by
  funext i
  fin_cases i <;> simp [cross,d.sub,prodD d] <;> ring

lemma dif_smul (d : Law D) (r : A) (x : V A) :
    D ∘ (r • x)=(D r) • x+r • (D ∘ x) := funext fun _ => prodD d _ _

lemma dif_add (d : Law D) (x y : V A) :
    D ∘ (x+y)=(D ∘ x)+(D ∘ y) := funext fun _ => d.add _ _

lemma dif_sub (d : Law D) (x y : V A) :
    D ∘ (x-y)=(D ∘ x)-(D ∘ y) := funext fun _ => d.sub _ _

lemma dif_zero (d : Law D) : D ∘ (0:V A)=0 := funext fun _ => d.zero
lemma dif_sq (d : Law D) (x : V A) : D (x ⋆₃ x)=2*(x ⋆₃ (D ∘ x)) := by
  rw [dif_dot d,dot_comm (D ∘ x),two_mul]

lemma dif_two (d : Law D) : D 2=0 := by rw [←one_add_one_eq_two,d.add,d.one,zero_add]

variable {x u : V A} {W p : A}

lemma Pulse.first (d : Law D) (dx : D ∘ x=u) (du : D ∘ u=0)
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) :
    (x ⋆₃ x)*D (D p)+(x ⋆₃ u)*D p-(u ⋆₃ u)*p=D W := by
  unfold Pulse at e
  have t := congrArg D e
  rw [d.sub,prodD d,prodD d,dif_sq d,dif_dot d,dx,du,dot_zero] at t
  linear_combination t

lemma Pulse.second (d : Law D) (dx : D ∘ x=u) (du : D ∘ u=0)
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) :
    (x ⋆₃ x)*D (D (D p))+3*(x ⋆₃ u)*D (D p)=D (D W) := by
  have t := congrArg D (e.first d dx du)
  rw [d.sub,d.add,prodD d,prodD d,prodD d,dif_sq d,dif_dot d,dif_sq d,
    dx,du,dot_zero,dot_zero] at t
  linear_combination t

lemma Pulse.square (d : Law D) (dx : D ∘ x=u) (du : D ∘ u=0)
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) (z : D (D W)=0) :
    D ((x ⋆₃ x)*(((x ⋆₃ x)*D (D p))*((x ⋆₃ x)*D (D p))))=0 := by
  have t := (e.second d dx du).trans z
  simp only [prodD d,dif_sq d,dx]
  linear_combination 2*(x ⋆₃ x)^2*D (D p)*t

def det2 (x u : V A) := (x ⋆₃ x)*(u ⋆₃ u)-(x ⋆₃ u)^2

lemma Pulse.identity (d : Law D) (dx : D ∘ x=u) (du : D ∘ u=0)
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) (z : D (D p)=0) :
    det2 x u*p=(x ⋆₃ u)*W-(x ⋆₃ x)*D W := by
  have t := e.first d dx du
  rw [z] at t
  unfold Pulse at e
  unfold det2
  linear_combination (x ⋆₃ u)*e - (x ⋆₃ x)*t
end basic

#print axioms Pulse.identity
end
end Three
