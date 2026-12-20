import SweepSpin

/-! The infinitesimal generator of a rotation spans the changes
which fix every polynomial invariant of this rotation. -/
namespace Three.RealPhase.Data.Spin
noncomputable section
open Symmetry
variable {m : Data} {ω : V ℝ} {D : Phase → Phase} {E : Type} [Field E]
  {φ : Phase →+* E} {Z : Phase → E} {x : V Phase} {J : Ideal Phase}
  (a : m.Spin ω D) (z : Rule φ Z) (f : ∀ b, D b=0 → Z b=0)
  (s : x∈columns) (n : ((sc ∘ ω) ×₃ x) ⋆₃ ((sc ∘ ω) ×₃ x)∉RingHom.ker φ)
include a z f s n

lemma fixed (k : Z ∘ x=0) : ∀ r, Z r=0 := by
  have b (r) : Z (sc r)=0 := f _ (a.const r)
  have u : Z ∘ (sc ∘ ω)=0 := funext fun _ => b _
  have d : ((φ ∘ (sc ∘ ω)) ×₃ (φ ∘ x)) ⋆₃ (φ ∘ ((sc ∘ ω) ×₃ x))≠0 := by
    rw [←map_cross,←map_dot]
    exact n
  apply by_columns z b
  intro y t
  apply perp_zero d
  · have r := f _ (a.axis t)
    rwa [z.dot3d,u,zero_dot,zero_add] at r
  · have r := f _ (a.dot s t)
    rwa [z.dot3d,k,zero_dot,zero_add] at r
  · have r := f _ (a.volume s t)
    rwa [z.dot3d,z.cross3d,u,k,cross_zero,zero_cross,zero_add,zero_dot,zero_add] at r

lemma tangent [CharZero E] : ∃ c : E, ∀ r, Z r=c*φ (D r) := by
  let u := φ ∘ (sc ∘ ω)
  let v := φ ∘ x
  have d : u ×₃ v ⋆₃ u ×₃ v≠0 := by
    dsimp only [u,v]
    rw [←map_cross,←map_dot]
    exact n
  have i : u ⋆₃ (Z ∘ x)=0 := by
    have r := f _ (a.axis s)
    rwa [z.dot3d,show Z ∘ (sc ∘ ω)=0 from funext fun _ => f _ (a.const _),
      zero_dot,zero_add] at r
  have j : v ⋆₃ (Z ∘ x)=0 := by
    have r := f _ (a.dot s s)
    rw [z.dot3d,dot_comm,←two_mul] at r
    exact (mul_eq_zero.mp r).resolve_left (by norm_num)
  rw [cross_sq] at d
  obtain ⟨c,e⟩ := perp_both d i j
  let W := fun r => Z r-c*φ (D r)
  have l : Rule φ W := z.minus ((a.change.law.post φ).scale c)
  have h (r) (w : D r=0) : W r=0 := by simp [W,f r w,w]
  have b : W ∘ x=0 := by
    have p : Z ∘ x=c • (φ ∘ (D ∘ x)) := by rw [a.turns _ s,map_cross];exact e
    exact funext fun i => sub_eq_zero.mpr (congrFun p i)
  exact ⟨c,fun r => sub_eq_zero.mp (a.fixed l h s n b r)⟩

omit z f n in
lemma transverse (v : ((sc ∘ ω) ×₃ x) ⋆₃ ((sc ∘ ω) ×₃ x)∉J)
    (w : ¬Maintains D J) : Transverse D J := by
  intro K _ _ t
  obtain ⟨c,k⟩ := a.tangent t.law t.fixed s (fun e => v ((t.ker _).mp e))
  by_cases b : c=0
  · intro r;rw [k,b,zero_mul]
  exfalso
  apply w
  intro r g
  exact (t.ker _).mp ((mul_eq_zero.mp ((k r).symm.trans (t.kills _ g))).resolve_left b)

end
end Three.RealPhase.Data.Spin
