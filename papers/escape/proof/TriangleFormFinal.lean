import TriangleFormAll

/-! All real triangles on an invariant prime of height five obey one common restriction on their plane normals. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


variable {S : Set Snapshot}

theorem restriction (p : P.IsPrime) (b : P.height = 5) (k : m.joint h ℓ ≤ P)
    (u : m.Invariant P) (v : ∀ r ∈ S, m.Valid r) (z : P ≤ equationsOf S)
    (x : ∃ r ∈ S, area r ≠ 0) : planeRelation S := by
  have n : ¬Horizontal P := by
    intro d
    have t := horizontal_gap p d k u
    rw [b] at t
    norm_num at t
  have w : HasPoint m P := by
    obtain ⟨r,t,a⟩ := x
    exact ⟨r,v _ t,a,fun _ e => RingHom.mem_ker.mpr (z e _ ⟨r,t,rfl⟩)⟩
  have a := full ⟨p,b.le,k,n⟩ w u
  obtain ⟨f,t,_,y⟩ := RealPhase.Data.visible p n
  have nf : f ≠ 0 := by
    rintro rfl
    apply y
    rw [map_zero,map_zero,map_zero]
    exact P.zero_mem
  obtain ⟨i,j,g⟩ := visible_normal nf
  obtain ⟨i₁,j₁,_,d⟩ := clear_pair g
  rw [eval_area] at d
  refine ⟨_,⟨i₁,j₁,d⟩,?_⟩
  intro r h s
  rw [eval_normal,shear,shear]
  have e (f) (y : f ∈ projection P) : eval r.1.pair f = 0 := by
    rw [←applyQ (v r h)]
    exact z y _ ⟨r,h,rfl⟩
  exact a.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) e _ _ _ _ _ t

end
end Three.TriangleForm
