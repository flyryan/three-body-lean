module

public import Tern.Twins

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

/-- Comparing edges avoids choosing an inertial frame. -/
def defect (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (Q:Row ι ℝ) (l r:ι) :=
   Q r-Q l-move Z b (Q (π r)-Q (π l))

lemma reverse_defect (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (Q:Row ι ℝ) (l r:ι):
    defect π Z b Q r l= -defect π Z b Q l r:=by
  simp only [defect,move_sub]
  abel

lemma Twins.pair_edge (g:Twins m u o i j k π b) (Z:V ℝ) (Q:Row ι ℝ) :
    move Z b (Q (π i)-Q (π o))=move Z false (Q i-Q o):=by
  rw [g.finish,g.start]
  cases b
  · rfl
  simp only [ite_true,move,Tilt.mirror,Bool.false_eq_true,ite_false,sub_dotProduct]
  rw [show 2*(Q o ⬝ᵥ Z-Q i ⬝ᵥ Z)/(Z ⬝ᵥ Z)= -(2*(Q i ⬝ᵥ Z-Q o ⬝ᵥ Z)/(Z ⬝ᵥ Z)) by ring,
    neg_smul]
  abel

lemma Twins.length (g:Twins m u o i j k π b) (Z:V ℝ) (Q:Row ι ℝ):
    len (move Z b (Q (π i)-Q (π o)))=len (Q i-Q o):=by
  rw [g.pair_edge,move_length]

variable [Fintype ι]

def centered (m:ι→ℝ) (u:Row ι ℝ) (o:ι) (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool)
    (Q:Row ι ℝ) (l:ι):=
  Q l-mean m u o Q-move Z b (Q (π l)-mean m u o Q)

lemma subtract_centers (m:ι→ℝ) (u:Row ι ℝ) (o:ι) (π:Equiv.Perm ι) (Z:V ℝ)
    (b:Bool) (Q:Row ι ℝ) (l r:ι):
    centered m u o π Z b Q r-centered m u o π Z b Q l=defect π Z b Q l r:=by
  simp only [centered,defect,move_sub]
  abel

lemma Twins.mean_map (g:Twins m u o i j k π b) (Q:Row ι ℝ):
    mean m u o Q=(m o+m i)⁻¹ • (m o • Q (π o)+m i • Q (π i)):=by
  rw [g.two_mean,g.start,g.finish]
  have p:=g.weights o
  rw [g.start] at p
  cases b
  · rfl
  simp only [ite_true] at p ⊢
  rw [p,add_comm (m o • Q o)]

lemma Twins.center_pair (g:Twins m u o i j k π b) (p:∀l,0<m l)
    (Q:Row ι ℝ) (Z:V ℝ):
    centered m u o π Z b Q o=(-share m i o) • defect π Z b Q o i ∧
    centered m u o π Z b Q i=share m o i • defect π Z b Q o i:=by
  have n:=add_pos (p o) (p i)
  have eq (A B:V ℝ):
      A-(m o+m i)⁻¹ • (m o • A+m i • B)=(-share m i o) • (B-A) ∧
      B-(m o+m i)⁻¹ • (m o • A+m i • B)=share m o i • (B-A):=by
    constructor <;> ext r <;> simp only [share,add_comm (m i) (m o),Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp <;> ring
  have c:=eq (Q o) (Q i)
  have d:=eq (Q (π o)) (Q (π i))
  rw [←g.two_mean] at c
  rw [←g.mean_map] at d
  constructor
  · rw [centered,c.1,d.1,move_smul,←smul_sub,defect]
  rw [centered,c.2,d.2,move_smul,←smul_sub,defect]

end Tern
