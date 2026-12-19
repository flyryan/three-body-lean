import TiltShear

/-! At nonzero angular momentum, the common plane forced by a
projective restriction is perpendicular to the given angular vector. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open MvPolynomial Restriction Three.RealPhase.Data.Frame
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
  (t : (cartEquations S).height=6) (u : m.Persists S)
  (l : ℓ≠0) (b : planeRelation S)

lemma read_pair {r : Snapshot} (v : m.Valid r) :
    observe (relative r) ∘ Xcol=r.1.b-r.1.a ∧ observe (relative r) ∘ Ycol=r.1.c-r.1.b := by
  have e : observe (relative r)=atState (r.1.admissible.mpr v.1) r.2.pair := sample_eq _ _
  rw [e,Xcol,Ycol,at_q,at_q,Triple.ex,Triple.ey]
  exact ⟨rfl,rfl⟩

include s p t u l b
lemma identity : test m ℓ∈positionEquations S := by
  intro r k
  have v := (s k).1
  have w := obstructed s p t u l b _ (Set.mem_image_of_mem _ k)
  have a := (read_angular v).trans (s k).2.2
  have q := geometric m ℓ v a
  dsimp only at q
  rw [q,neg_eq_zero,(read_pair v).1,(read_pair v).2] at w
  rw [pair_eq,read_test];exact w

lemma positions {r} (j : r∈S) (v : area r≠0) :
    ℓ ⋆₃ (r.1.b-r.1.a)=0 ∧ ℓ ⋆₃ (r.1.c-r.1.b)=0 := by
  have k := all_plane s p t.le u b
  apply shear_test (a:=α m) (b:=β m) (c:=γ m)
    (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)).ne' v
  intro d e f g
  rw [←read_test]
  exact k.closed (fun _ a => a _ j) d e f g _ (identity s p t u l b)

theorem normal : ∀ r∈S, inPlane ℓ r := by
  obtain ⟨x,j,z⟩ := six_triangle s p t.le u
  obtain ⟨i,y⟩ := exists_coord z
  have q := (same_prime s).mp p
  have d := invariant_set (m:=m) (fun _ k => (s k).1) u
  have e : normalXY i∉equationsOf S := fun a =>
    y ((congrFun (read_area (s j).1) i).symm.trans (a _ (Set.mem_image_of_mem _ j)))
  have fixed (f) (a : ∀ r∈S, area r≠0 → observe (relative r) f=0) :
      f∈equationsOf S := by
    apply (q.mem_or_mem (show normalXY i*f∈equationsOf S from ?_)).resolve_left e
    rintro _ ⟨r,w,rfl⟩
    rw [map_mul]
    by_cases n : area r=0
    · rw [show observe (relative r) (normalXY i)=0 from
        congrFun ((read_area (s w).1).trans n) i,zero_mul]
    rw [a _ w n,mul_zero]
  have x₀ : dot ℓ Xcol∈equationsOf S := fixed _ (fun _ j v => by
    rw [read_dot (s j).1,(read_pair (s j).1).1]
    exact (positions s p t u l b j v).1)
  have y₀ : dot ℓ Ycol∈equationsOf S := fixed _ (fun _ j v => by
    rw [read_dot (s j).1,(read_pair (s j).1).2]
    exact (positions s p t u l b j v).2)
  have vel (e : Edge) (a : dot ℓ (edgeP e)∈equationsOf S) : dot ℓ (edgeV e)∈equationsOf S := by
    have w := d _ a
    rw [dot,dif_dot m.law,m.dvec,zero_dot,zero_add,m.dpos] at w
    exact w
  intro r k
  apply (plane_columns (s k).1).mpr
  intro v h
  have g : dot ℓ v∈equationsOf S := by
    simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact x₀
    · exact y₀
    · exact vel _ x₀
    · exact vel _ y₀
  exact g _ (Set.mem_image_of_mem _ k)

end
end Three.RealPhase.Data.Tilt
