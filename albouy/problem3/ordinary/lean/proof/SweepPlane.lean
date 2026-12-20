import SweepCone

/-! On the zero angular level a restriction of the planes at height
six forces all configurations and velocities into one common plane. -/
namespace Three.RealPhase.Data.Directions
noncomputable section
open Restriction
variable {m : Data} {S : Set Snapshot} {r : Snapshot} {h : ℝ}
  (s : S ⊆ m.shell h 0) (u : m.Persists S) (p : (cartEquations S).IsPrime)
  (t : (cartEquations S).height=6) (b : planeRelation S)
include s u p t b

lemma common (k : r∈S) (n : area r≠0) (x) (w : x∈S) :
    ∃ c : ℝ, area x=c • area r := by
  apply tilt_real n
  funext i
  rw [←unit_dot (area r ×₃ area x),dot_cycle]
  let ω := unit i ×₃ area r
  obtain ⟨D,a⟩ := m.spin ω
  obtain ⟨T,l,v,q,g,f⟩ := a.envelope s (cross_zero _) u p t b
  have y := perpendicular a v q g f (l k) n (cross_dot_r _ _)
  have o := y _ (Set.mem_image_of_mem _ (l w))
  rw [map_dot,read_area (s w).1,
    show observe (relative x) ∘ (sc ∘ ω)=ω from funext fun _ => read_scalar (s w).1 _] at o
  exact o

theorem common_plane (k : r∈S) (n : area r≠0) :
    ∀ x∈S, Frame.inPlane (area r) x := by
  obtain ⟨i,y⟩ := exists_coord n
  have q := (same_prime s).mp p
  have e : normalXY i∉equationsOf S := fun a =>
    y ((congrFun (read_area (s k).1) i).symm.trans (a _ (Set.mem_image_of_mem _ k)))
  intro x j
  apply (Frame.plane_columns (s j).1).mpr
  intro v d
  suffices Frame.dot (area r) v∈equationsOf S from this _ (Set.mem_image_of_mem _ j)
  apply (q.mem_or_mem (show normalXY i*Frame.dot (area r) v∈equationsOf S from ?_)).resolve_left e
  rintro _ ⟨a,w,rfl⟩
  rw [map_mul,show observe (relative a) (normalXY i)=area a i from
      congrFun (read_area (s w).1) i,Frame.read_dot (s w).1]
  have l := (Frame.plane_columns (s w).1).mp (spontaneous (s w)) _ d
  rw [Frame.read_dot (s w).1] at l
  obtain ⟨c,z⟩ := common s u p t b k n _ w
  rw [z,mul_dot] at l
  rw [z,Pi.smul_apply,smul_eq_mul,mul_comm c,mul_assoc,l,mul_zero]
end
end Three.RealPhase.Data.Directions
