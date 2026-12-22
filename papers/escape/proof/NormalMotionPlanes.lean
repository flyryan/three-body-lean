import NormalMotionExtension

/-! All equations that survive scaling are tested on the whole common plane, including degenerate pairs. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


def planar (l : V ℝ) : Ideal R where
  carrier := {f | ∀ x y : V ℝ, x ⋆₃ l=0 → y ⋆₃ l=0 → eval (pack x y) f=0}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun {_ _} h k x y p q => by rw [map_add,h x y p q,k x y p q,zero_add]
  smul_mem' := fun a b h x y p q => by
    change eval (pack x y) (a*b)=0
    rw [map_mul,h x y p q,mul_zero]

lemma representation (a : area r≠0) (e : area r ⋆₃ z=0) :
    ∃ p q : ℝ, z=p • (r.1.b-r.1.a)+q • (r.1.c-r.1.b) := by
  obtain ⟨p,q,t⟩ := Jacobi.span e a
  exact ⟨p,q,by rw [←sub_eq_zero,←sub_sub];exact t⟩

lemma cone_eq (n : ∃ r∈S, area r≠0) (c : Restriction.All (Projective.cone S))
    (k : ℓ≠0) (b : ∀ r∈S, inPlane ℓ r) :
    Projective.cone S=planar ℓ := by
  apply le_antisymm
  · intro f h x y i j
    obtain ⟨r,p,a⟩ := n
    obtain ⟨t,w⟩ := Restriction.parallel k (b r p)
    obtain ⟨d,e,u⟩ := representation (z:=x) a (by
      rw [w,mul_dot,dot_comm,i,mul_zero])
    obtain ⟨l,g,v⟩ := representation (z:=y) a (by
      rw [w,mul_dot,dot_comm,j,mul_zero])
    rw [u,v]
    exact c.closed (fun _ o => Projective.ordinary o p) d e l g _ h
  intro f h r j t
  have e (x y : V ℝ) : t • pack x y=pack (t • x) (t • y) := by
    funext i
    cases i <;> rfl
  rw [pair_eq,e]
  exact h _ _ (by rw [mul_dot,(b r j).1,mul_zero]) (by rw [mul_dot,(b r j).2.1,mul_zero])

end
end Three.NormalMotion
