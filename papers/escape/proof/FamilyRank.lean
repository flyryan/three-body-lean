import FamilyColumns

/-! A position-only infinitesimal test. The three fixed pairings
with the axis, one off-axis column and their cross determine all
other cols, without using velocities or distance roots. -/
namespace Three.RealPhase.Data.Family.Pos
noncomputable section
open Symmetry Restriction MvPolynomial

structure Model (ω : V ℝ) (D : R → R) : Prop where
  law : Law D
  const : ∀ r, D (C r)=0
  turns : ∀ x∈cols, D ∘ x=(C ∘ ω) ×₃ x

lemma model (ω) : Model ω (turn ω) := ⟨law _,const _,fun _ k => turns ω k⟩

namespace Model
variable {ω : V ℝ} {D : R → R} {x y : V R} (a : Model ω D)
include a

lemma dot (s : x∈cols) (t : y∈cols) : D (x ⋆₃ y)=0 := by
  rw [dif_dot a.law,a.turns _ s,a.turns _ t]
  simp [cross,dot3];ring

lemma axis (s : x∈cols) : D ((C ∘ ω) ⋆₃ x)=0 := by
  rw [dif_dot a.law,a.turns _ s,
    show D ∘ (C ∘ ω)=0 from funext fun _ => a.const _,zero_dot,zero_add,dot_cycle,
    cross_self,zero_dot]

lemma volume (s : x∈cols) (t : y∈cols) :
    D (((C ∘ ω) ×₃ x) ⋆₃ y)=0 := by
  have u : Moves D 0 (C ∘ ω) (C ∘ ω) := by
    rw [Moves,Three.RealPhase.turn,cross_self,zero_smul,zero_add]
    exact funext fun _ => a.const _
  have v : Moves D 0 (C ∘ ω) x := by rw [Moves,Three.RealPhase.turn,zero_smul,zero_add,a.turns _ s]
  have b : Moves D 0 (C ∘ ω) y := by rw [Moves,Three.RealPhase.turn,zero_smul,zero_add,a.turns _ t]
  simpa using (u.wedge a.law v).dot a.law b

end Model

namespace Model
variable {ω : V ℝ} {D : R → R} {E : Type} [Field E]
  {φ : R →+* E} {Z : R → E} {x : V R} {J : Ideal R}
  (a : Model ω D) (z : Rule φ Z) (f : ∀ b, D b=0 → Z b=0)
  (s : x∈cols) (n : ((C ∘ ω) ×₃ x) ⋆₃ ((C ∘ ω) ×₃ x)∉RingHom.ker φ)
include a z f s n

lemma fixed (k : Z ∘ x=0) : ∀ r, Z r=0 := by
  have b (r) : Z (C r)=0 := f _ (a.const r)
  have u : Z ∘ (C ∘ ω)=0 := funext fun _ => b _
  have d : ((φ ∘ (C ∘ ω)) ×₃ (φ ∘ x)) ⋆₃ (φ ∘ ((C ∘ ω) ×₃ x))≠0 := by
    rw [←map_cross,←map_dot]
    exact n
  apply determines z b
  intro y t
  apply perp_zero d
  · have r := f _ (a.axis t)
    rwa [z.dot3d,u,zero_dot,zero_add] at r
  · have r := f _ (a.dot s t)
    rwa [z.dot3d,k,zero_dot,zero_add] at r
  · have r := f _ (a.volume s t)
    rwa [z.dot3d,z.cross3d,u,k,cross_zero,zero_cross,zero_add,zero_dot,zero_add] at r

lemma tangent [CharZero E] : ∃ c : E, ∀ r, Z r=c*φ (D r) := by
  let u := φ ∘ (C ∘ ω)
  let v := φ ∘ x
  have d : u ×₃ v ⋆₃ u ×₃ v≠0 := by
    dsimp only [u,v]
    rw [←map_cross,←map_dot]
    exact n
  have i : u ⋆₃ (Z ∘ x)=0 := by
    have r := f _ (a.axis s)
    rwa [z.dot3d,show Z ∘ (C ∘ ω)=0 from funext fun _ => f _ (a.const _),
      zero_dot,zero_add] at r
  have j : v ⋆₃ (Z ∘ x)=0 := by
    have r := f _ (a.dot s s)
    rw [z.dot3d,dot_comm,←two_mul] at r
    exact (mul_eq_zero.mp r).resolve_left (by norm_num)
  rw [cross_sq] at d
  obtain ⟨c,e⟩ := perp_both d i j
  let W := fun r => Z r-c*φ (D r)
  have l : Rule φ W := z.minus ((a.law.post φ).scale c)
  have h (r) (w : D r=0) : W r=0 := by simp [W,f r w,w]
  have b : W ∘ x=0 := by
    have p : Z ∘ x=c • (φ ∘ (D ∘ x)) := by rw [a.turns _ s,map_cross];exact e
    exact funext fun i => sub_eq_zero.mpr (congrFun p i)
  exact ⟨c,fun r => sub_eq_zero.mp (a.fixed l h s n b r)⟩

omit z f n in
lemma transverse (v : ((C ∘ ω) ×₃ x) ⋆₃ ((C ∘ ω) ×₃ x)∉J)
    (w : ¬Maintains D J) : Transverse D J := by
  intro K _ _ t
  obtain ⟨c,k⟩ := a.tangent t.law t.fixed s (fun e => v ((t.ker _).mp e))
  by_cases b : c=0
  · intro r;rw [k,b,zero_mul]
  exfalso
  apply w
  intro r g
  exact (t.ker _).mp ((mul_eq_zero.mp ((k r).symm.trans (t.kills _ g))).resolve_left b)

end Model
end
end Three.RealPhase.Data.Family.Pos
