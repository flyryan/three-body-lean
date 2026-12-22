import TraceOrdinary

/-! Rigidity at the next possible height. In one fixed plane at
zero angular momentum, the presence of exactly eight independent
equations forces invariance under infinitesimal in-plane rotations. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry Restriction
variable {m : Data} {n : V ℝ} {D : Phase → Phase} {h : ℝ} {S : Set Snapshot}

lemma Trace.plane_extension (a : m.Spin n D) (s : S ⊆ m.shell h 0)
    {T} (l : T ⊆ m.shell h 0)
    (f : equationsOf T=core a.change.law (equationsOf S))
    (g : ∀ r∈S, Frame.inPlane n r) : ∀ r∈T, Frame.inPlane n r := by
  intro r j
  apply (Frame.plane_columns (l j).1).mpr
  intro x b
  suffices Frame.dot n x∈equationsOf T from this _ (Set.mem_image_of_mem _ j)
  rw [f]
  apply core_fixed a.change.law
  · rw [a.turns_dot (a.turns _ b),dot_cycle,cross_self,zero_dot]
  rintro _ ⟨y,k,rfl⟩
  exact (Frame.plane_columns (s k).1).mp (g _ k) _ b

theorem eight_rotation (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (t : (cartEquations S).height=8)
    (v : n≠0) (g : ∀ r∈S, Frame.inPlane n r) (a : m.Spin n D) :
    Maintains D (equationsOf S) := by
  by_contra w
  obtain ⟨T,_,j,b,d,r,f,_⟩ := a.extend s (cross_zero _) u p w
  have e : (cartEquations T).height+1=7+1 := by rw [←r,t];norm_num
  exact fixed_no_seven j d b ⟨n,v,Trace.plane_extension a s j f g⟩
    (le_antisymm ((ENat.add_le_add_iff_right (by simp)).mp e.le)
      ((ENat.add_le_add_iff_right (by simp)).mp e.ge))

theorem six_rotation (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (t : (cartEquations S).height=6)
    (v : n≠0) (g : ∀ r∈S, Frame.inPlane n r) (a : m.Spin n D) :
    Maintains D (equationsOf S) := by
  by_contra w
  obtain ⟨T,_,j,_,d,r,f,_⟩ := a.extend s (cross_zero _) u p w
  have y := fixed_lower j d ⟨n,v,Trace.plane_extension a s j f g⟩
  have z : (6:ℕ∞)+1≤6 := (add_le_add_left y _).trans (r.symm.trans t).le
  norm_num at z

theorem plane_rotation_cost (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (v : n≠0) (g : ∀ r∈S, Frame.inPlane n r)
    (a : m.Spin n D) (w : ¬Maintains D (equationsOf S)) : 9≤(cartEquations S).height := by
  rcases fixed_gap s p u ⟨n,v,g⟩ with t|t
  · exact (w (six_rotation s p u t v g a)).elim
  apply (ENat.add_one_le_iff (by simp : (8:ℕ∞)≠⊤)).mpr
  exact lt_of_le_of_ne t fun z => w (eight_rotation s p u z.symm v g a)

end
end Three.RealPhase.Data
