import NormalMotionTransport

/-! Primality extends the position conclusion past singular gradients and all lineups. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


theorem normal (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
    (c : Restriction.All (Projective.cone S)) (b : planeRelation S) :
    ∀ r∈S, inPlane ℓ r := by
  obtain ⟨x,j,z⟩ := n
  obtain ⟨i,y⟩ := exists_coord z
  have q := (same_prime s).mp p
  have d := invariant_set (m:=m) (fun _ k => (s k).1) u
  obtain ⟨f,v,t,w,k,e⟩ := Directions.available (m:=m) (fun _ a => (s a).1) ⟨x,j⟩ b
  have h : normalXY i∉equationsOf S := fun a =>
    y ((congrFun (read_area (s j).1) i).symm.trans (a _ (Set.mem_image_of_mem _ j)))
  have fixed (l) (a : ∀ r∈S, area r≠0 → eval (t • area r) ∘ grad f≠0 →
      observe (relative r) l=0) : l∈equationsOf S := by
    apply (q.mem_or_mem (show normalXY i*l∈equationsOf S from ?_)).resolve_left h
    apply (q.mem_or_mem (show Directions.scaled t (grad f k)*(normalXY i*l)∈equationsOf S
      from ?_)).resolve_left e
    rintro _ ⟨r,o,rfl⟩
    rw [map_mul,map_mul]
    by_cases m₀ : area r=0
    · rw [show observe (relative r) (normalXY i)=0 from
        congrFun ((read_area (s o).1).trans m₀) i,zero_mul,mul_zero]
    by_cases r₀ : eval (t • area r) ∘ grad f=0
    · rw [←RingHom.comp_apply,Directions.reading (s o).1,
        show eval (t • area r) (grad f k)=0 from congrFun r₀ k,zero_mul]
    rw [a r o m₀ r₀,mul_zero,mul_zero]
  have x₀ : dot ℓ Xcol∈equationsOf S := fixed _ (fun _ o l g => by
    rw [read_dot (s o).1,(Tilt.read_pair (s o).1).1]
    exact (aim s u v w c o l g).1)
  have y₀ : dot ℓ Ycol∈equationsOf S := fixed _ (fun _ o l g => by
    rw [read_dot (s o).1,(Tilt.read_pair (s o).1).2]
    exact (aim s u v w c o l g).2)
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
end Three.NormalMotion
