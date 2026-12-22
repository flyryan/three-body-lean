import JacobiPairing

/-! Transformation of the three pair accelerations. Keeping the physical
inverse-distance cubes fixes both signs and factors. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {φ : Phase →+* E} {h : ℝ} {g : Mix E} {F Z : E → E} {s : E}

lemma piece (g : Mix E) (m : Data) (φ : Phase →+* E) (u : Edge → ℝ) (i) :
    φ ∘ m.forcePart u (Mix.edge i)=
    pull (g.dir i) (g.alt i) (scalar φ (m.coupling (Mix.edge i))) (radius φ i)
      (scalar φ (u (Mix.edge i))) (X g φ) (Y g φ) := by
  rw [Data.forcePart,smap,map_mul,Fibre.weight,g.edge_split];rfl

lemma total_force (g : Mix E) (m : Data) (h : ℝ) (φ : Phase →+* E) (s : E) (u : Edge → ℝ) :
    φ ∘ m.total u= -(read g m h φ s).field (fun i => scalar φ (u (Mix.edge i))) := by
  have j (x : V Phase) : φ ∘ (-x)= -(φ ∘ x) := funext fun _ => map_neg _ _
  rw [Data.total,j,map_addv,map_addv]
  exact congrArg Neg.neg (congrArg₂ (·+·)
    (congrArg₂ (·+·) (piece g m φ u 0) (piece g m φ u 1)) (piece g m φ u 2))

lemma scale_field (S : System E) (a : E) (u : I → E) :
    S.field (fun i => a*u i)=a • S.field u := by
  simp only [System.field,total,pull,smul_add,smul_smul,mul_assoc]

lemma add_field (S : System E) (u v : I → E) :
    S.field (fun i => u i+v i)=S.field u+S.field v := by
  simp only [System.field,total,pull,add_mul,add_smul]
  abel

namespace Source
variable (o : Source g m h φ F)
include o

lemma left (s : E) : F ∘ speed₁ φ=g.a • (-(read g m h φ s).field g.dir) := by
  have e : F ∘ speed₁ φ=φ ∘ (m.derivative ∘ edgeV .x) := funext fun _ => o.flow _
  rw [e,m.force_left,total_force g m h φ s]
  simp only [o.column₁,scale_field,smul_neg]

lemma right (s : E) : F ∘ speed₂ φ=
    g.c • (-(read g m h φ s).field g.dir)+g.b • (-(read g m h φ s).field g.alt) := by
  have e : F ∘ speed₂ φ=φ ∘ (m.derivative ∘ edgeV .y) := funext fun _ => o.flow _
  rw [e,m.force_right,total_force g m h φ s]
  simp only [o.column₂,add_field,scale_field,smul_neg,neg_add]

theorem accel (s : E) :
    F ∘ (F ∘ X g φ)= -(read g m h φ s).field g.dir ∧
    F ∘ (F ∘ Y g φ)= -(read g m h φ s).field g.alt := by
  have u := (o.constant o.real).differentiate o.law (speed₁ φ) (speed₂ φ)
  rw [o.rates.1,o.rates.2,U,W,u.1,u.2]
  exact g.undo (o.left s) (o.right s)

end Source
end
end Three.Jacobi
