import FamilyFixed

/-! A direction polynomial is imposed on all scales of a normal.
At a lineup the condition also sees the velocities through a choice
of supporting plane. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction MvPolynomial
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {r : Snapshot} {e : ℕ∞}
  {F : Normals}

def restrict (m : Data) (h : ℝ) (T : Set Snapshot) (F : Normals) :=
  T ∩ supported m h F

def flat (T : Set Snapshot) (n : V ℝ) := {r∈T | Frame.inPlane n r}

def direction (S : Set Snapshot) (F : Normals) :=
  (∃ x y : V ℝ, eval (x ×₃ y) F≠0) ∧ ∀ x∈S, ∀ t : ℝ, eval (t • area x) F=0

lemma restrict_motion (m : Data) (h : ℝ) (u : m.Persists T) (F) :
    m.Persists (restrict m h T F) :=
  fun _ _ _ c _ _ i j k => ⟨u c i j k.1,supports m h F c i j k.2⟩

lemma flat_motion (t : T ⊆ m.shell h 0) (u : m.Persists T) (n) :
    m.Persists (flat T n) := by
  intro I p v c s w i j k
  have l := u c i j k.1
  have y := (Frame.plane_zero (t k.1).1 n).mp k.2
  exact ⟨l,(Frame.plane_zero (t l).1 n).mpr
    (propagation (Frame.plane_stable m _) c.project i j y)⟩

lemma dense (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime) (i : S ⊆ T)
    (n : ∃ r∈S, area r≠0) (z : direction S F) :
    equationsOf (restrict m h T F)≤equationsOf S := by
  obtain ⟨r,k,v⟩ := n
  obtain ⟨j,w⟩ := exists_coord v
  have a : normalXY j∉equationsOf S := fun b =>
    w ((congrFun (read_area (s k).1) j).symm.trans (b _ (Set.mem_image_of_mem _ k)))
  intro f t
  apply (((same_prime s).mp p).mem_or_mem
    (show normalXY j*f∈equationsOf S from ?_)).resolve_left a
  rintro _ ⟨b,g,rfl⟩
  rw [map_mul]
  by_cases l : area b=0
  · rw [show observe (relative b) (normalXY j)=0 from
       congrFun ((read_area (s g).1).trans l) j,zero_mul]
  have u : b∈restrict m h T F := ⟨i g,s g,_,l,spontaneous (s g),z.2 _ g⟩
  rw [t _ (Set.mem_image_of_mem _ u),mul_zero]

lemma strict (E : Enlargement m h S T e) (z : direction S F) :
    equationsOf T<equationsOf (restrict m h T F) := by
  refine lt_of_le_not_ge (antitone (fun _ k => k.1)) ?_
  intro l
  apply E.free
  refine ⟨F,z.1,?_⟩
  intro x g t
  have a : Directions.scaled t F∈equationsOf (restrict m h T F) := by
    rintro _ ⟨r,k,rfl⟩
    obtain ⟨n,w,b,d⟩ := k.2.2
    obtain ⟨c,u⟩ := Restriction.parallel w b
    rw [←RingHom.comp_apply,Directions.reading k.2.1.1,u,smul_smul]
    exact d _
  have y := l a _ (Set.mem_image_of_mem _ g)
  rw [←RingHom.comp_apply,Directions.reading (E.family.level g).1] at y
  exact y

end
end Three.RealPhase.Data.Family
