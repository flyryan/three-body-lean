import TiltEuler

/-! Two independent algebraic restrictions on positions force an
orientation restriction. Conversely, under an orientation restriction
all changes of the two columns preserve every position equation. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial

def positionEquations (S : Set Snapshot) : Ideal R where
  carrier := {f | ∀ r∈S, eval r.1.pair f=0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} h k r a => by rw [map_add,h r a,k r a,zero_add]
  smul_mem' := fun x y h r a => by
    change eval r.1.pair (x*y)=0
    rw [map_mul,h _ a,mul_zero]

namespace Tilt
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
  (t : (cartEquations S).height≤6) (u : m.Persists S)

lemma proj_eq (v : ∀ r∈S, m.Valid r) :
    positionEquations S=projection (equationsOf S) := by
  ext f
  constructor
  · intro b
    change embedQ f∈equationsOf S
    rintro _ ⟨r,k,rfl⟩
    rw [applyQ (v _ k)]
    exact b r k
  · intro b r k
    rw [←applyQ (v _ k)]
    exact (show embedQ f∈equationsOf S from b) _ (Set.mem_image_of_mem _ k)

include s p t u
theorem at_most_two : (positionEquations S).height≤2 := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have b := (same_prime s).mp p
  rw [cartesian_count v] at t
  rw [proj_eq v]
  exact joint b (by norm_num;exact t) (level_below s) (tri s t b (invariant_set v u))

lemma all_two (k : 2≤(positionEquations S).height) : All (positionEquations S) := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  have z := invariant_set v u
  rw [cartesian_count v] at t
  rw [proj_eq v] at k ⊢
  have n : Narrow m h ℓ (equationsOf S) := ⟨q,t,level_below s,tri s t q z,k⟩
  exact Tilt.all_moves n ⟨⟨q,le_rfl⟩,fun _ i _ => i.2⟩ v z

theorem two_plane (k : 2≤(positionEquations S).height) : planeRelation S := by
  have z := all_two s p t u k
  have w : positionEquations S≠⊥ := by
    intro e
    rw [e,Ideal.height_bot] at k
    norm_num at k
  obtain ⟨f,e,b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w
  obtain ⟨a,c,g⟩ := visible_normal b
  obtain ⟨x,y,_,l⟩ := clear_pair g
  rw [eval_area] at l
  refine ⟨inNormal a c f,⟨x,y,l⟩,?_⟩
  intro r i h
  rw [eval_normal,shear,shear]
  exact z.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ j => j r i) _ _ _ _ _ e

theorem all_plane (b : planeRelation S) : All (positionEquations S) := by
  by_cases k : 2≤(positionEquations S).height
  · exact all_two s p t u k
  have w : (positionEquations S).height≤1 := (ENat.lt_add_one_iff (by simp)).mp
    (by rw [show (1:ℕ∞)+1=2 by norm_num];exact lt_of_not_ge k)
  have v : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  rw [proj_eq v] at w ⊢
  exact ⟨all_low v q w b,all_low v q w b,all_low v q w b,all_low v q w b⟩

end Tilt
end
end Three.RealPhase.Data
