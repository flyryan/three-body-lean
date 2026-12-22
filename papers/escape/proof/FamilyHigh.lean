import FamilyEnvelope

/-! Restricting attention to proper families beyond the known plane
conditions survives adjoining all rotations. No new family of
height seven can become a height-six fixed-plane family by a sweep. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {h : ℝ} {S T : Set Snapshot} {D : Phase → Phase} {ω : V ℝ}

def high (S : Set Snapshot) :=
  6≤(cartEquations S).height ∧ ((cartEquations S).height=6 → ¬planeRelation S)

lemma above (v : 7≤(cartEquations S).height) : high S :=
  ⟨(by norm_num : (6:ℕ∞)≤7).trans v,fun h => by rw [h] at v;norm_num at v⟩

lemma high_step (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (v : high S)
    (a : m.Spin ω D) (g : Step m h 0 S T 1)
    (z : equationsOf T=core a.change.law (equationsOf S)) : high T := by
  by_cases q : (cartEquations S).height=6
  · have b := v.2 q
    have e := a.rigid_plane s (cross_zero _) u p q (.inr b)
    have i := z.trans (le_antisymm (core_le _ _) (maximal _ le_rfl e))
    have l : (cartEquations T).height=6 := by
      rw [cartesian_count (m:=m) (S:=T) (fun _ j => (g.level j).1),i,
        ←cartesian_count (m:=m) (S:=S) (fun _ j => (s j).1)]
      exact q
    exact ⟨l.ge,fun _ w => b (plane_sub g.sub w)⟩
  have k : 7≤(cartEquations S).height :=
    (ENat.add_one_le_iff (by simp : (6:ℕ∞)≠⊤)).mpr (lt_of_le_of_ne v.1 (Ne.symm q))
  have i : 6≤(cartEquations T).height :=
    (ENat.add_le_add_iff_right (by simp : (1:ℕ∞)≠⊤)).mp (k.trans g.bound)
  refine ⟨i,?_⟩
  intro t b
  obtain ⟨n,y,l⟩ := six_plane g.level g.prime t g.persists b
  have o : onePlane S := ⟨n,y,fun _ j => l _ (g.sub j)⟩
  have d := g.bound
  rw [t] at d
  exact fixed_no_seven s p u o (le_antisymm d k)

theorem Envelope.high (e : Envelope m h S T) (s : S ⊆ m.shell h 0)
    (p : (cartEquations S).IsPrime) (u : m.Persists S) (v : Family.high S) :
    Family.high T := by
  choose D a using fun i : Fin 3 => m.spin (unit i)
  obtain ⟨X,x,i⟩ := step (a 0) s (cross_zero _) p u
  obtain ⟨Y,y,j⟩ := step (a 1) x.level (cross_zero _) x.prime x.persists
  obtain ⟨U,t,k⟩ := step (a 2) y.level (cross_zero _) y.prime y.persists
  have f : equationsOf U=Axes.all a (equationsOf S) := by rw [k,j,i];rfl
  have b := (x.trans y).trans t
  rw [show (1:ℕ∞)+1+1=3 by norm_num] at b
  have r : Envelope m h S U := by
    refine ⟨b,?_,?_⟩
    · intro ω Z l
      rw [f]
      exact Axes.closed a _ l
    intro I l z
    rw [f]
    exact Axes.largest a l z
  have g := high_step s p u v (a 0) x i
  have d := high_step x.level x.prime x.persists g (a 1) y j
  rw [e.unique r]
  exact high_step y.level y.prime y.persists d (a 2) t k

end
end Three.RealPhase.Data.Family
