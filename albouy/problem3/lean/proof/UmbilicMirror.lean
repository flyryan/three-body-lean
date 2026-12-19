import UmbilicScale

/-! Select a direction with moving side and nonzero projected
coefficient. A second direction must give the same normalized length. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {m : Model E} {i j k : I} {D F Z : E → E} {a n w : V E} {b : E}

lemma third (_h : j≠i) : ∃ k : I, k≠i ∧ k≠j := by
  obtain ⟨u,v,s,t,r⟩ := RealPhase.Data.axes i
  by_cases l : u=j
  · subst j;exact ⟨_,t,r⟩
  exact ⟨_,s,l⟩

lemma three_only (h : j≠i) (u : k≠i) (v : k≠j) (r : I) :
    r=i ∨ r=j ∨ r=k := by
  exact (by decide : ∀ i j k r : Fin 3, j≠i → k≠i → k≠j → r=i ∨ r=j ∨ r=k) i j k r h u v

namespace Slice
variable (s : Slice c m D a) (g : m.Geometry c) (p : m.Positive)
include s g p

lemma select (z : a ⋆₃ m.x=0) :
    ∃ i, D (m.r i)≠0 ∧ a ⋆₃ m.p i≠0 := by
  by_contra! k
  have q (i j) (h : i≠j) (x : D (m.r i)≠0) (y : D (m.r j)≠0) : False := by
    apply s.nz
    exact separated g.tri (g.flat _) (g.flat _) (g.split _ _ h)
      (by rw [dot_comm,k i x]) (by rw [dot_comm,k j y]) (by rw [dot_comm,z])
  rcases s.moves_one g p (i:=0) (j:=1) (by decide) with x|x
  · rcases s.moves_one g p (i:=1) (j:=2) (by decide) with y|y
    · exact q 0 1 (by decide) x y
    exact q 0 2 (by decide) x y
  rcases s.moves_one g p (i:=0) (j:=2) (by decide) with y|y
  · exact q 1 0 (by decide) x y
  exact q 1 2 (by decide) x y

theorem reflection (z : a ⋆₃ m.x=0) {A B} (r : D A=0) (t : D B=0)
    (e : m.Balance a A B) :
    ∃ i j, j≠i ∧ D (m.r i)≠0 ∧ ∀ x, a ⋆₃ x=0 → m.p i ⋆₃ x=m.p j ⋆₃ x := by
  obtain ⟨i,y,h⟩ := s.select g p z
  have q : m.gap a i≠0 := by
    rw [Model.gap,z,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero p.rho.ne' h)
  obtain ⟨j,l,w,k⟩ := s.paired g p r t e y q
  have v := g.split i j l.symm
  rw [z,outer,dot_mul] at w
  have u := (mul_eq_zero.mp w.symm).resolve_left p.rho.ne'
  have x := (strict (g.unit i) (g.unit j) v).1
  have b := (mul_eq_zero.mp u).resolve_left (inv_ne_zero (by linarith))
  exact ⟨i,j,l,y,fun _ o => bisector (g.flat _) (g.flat _) v (g.unit _) (g.unit _) k h b o⟩
end Slice

#print axioms Slice.reflection
end
end Three.Umbilic
