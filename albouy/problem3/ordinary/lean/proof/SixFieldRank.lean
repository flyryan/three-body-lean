import SixFieldMove

/-! Every test of a coefficient variation is proportional to that variation. Moving a prime makes the factor zero. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}


variable (d : Parameter.Large η δ) (a : m.Transformation δ 0 0 0 0 D)
include d a

lemma transverse (u : ¬Maintains D J) : Transverse D J := by
  intro E _ _ z
  let c := z.z (sc η)
  let T := z.law.minus ((a.law.post z.φ).scale c)
  have j : ∀ x, z.z (sc x)-c*z.φ (D (sc x))=0 := by
    apply d.determined (T.pre sc)
    · show z.z (sc η)-c*z.φ (D (sc η))=0
      rw [a.action.real,d.one,map_one,map_one,mul_one,sub_self]
    intro x e
    show z.z (sc x)-c*z.φ (D (sc x))=0
    have v : D (sc x)=0 := by rw [a.action.real,e,map_zero]
    rw [z.fixed _ v,v,map_zero,mul_zero,sub_self]
  have t (b : Phase) (g : D b=0) : z.z b-c*z.φ (D b)=0 := by
    rw [z.fixed _ g,g,map_zero,mul_zero,sub_self]
  have y : ∀ x, z.z x-c*z.φ (D x)=0 :=
    RealPhase.determined T j (fun _ => t _ (position_fixed a _)) (fun _ => t _ (a.fixed_v _))
  unfold Maintains at u
  push Not at u
  obtain ⟨x,r,n⟩ := u
  have b : c=0 := by
    have e := y x
    rw [z.kills x r,zero_sub,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (fun v => n ((z.ker _).mp v))
  intro x
  have g := y x
  rwa [b,zero_mul,sub_zero] at g

lemma stable (p : P.IsPrime) (height : P.height=6)
    (v : m.joint h ℓ≤P) (u : m.Invariant P) (k : frozen m h ℓ δ)
    (b : ℓ≠0 ∨ Horizontal P) : Maintains D P := by
  have s : m.Sweep h ℓ D P := ⟨a.change,level a k v,fun _ _ _ => transverse d a⟩
  by_contra n
  obtain ⟨r,j,_⟩ := s.consequence p height u n
  rcases b with l|w
  · exact l r
  exact j (fun x y e => w x y (core_le _ _ e))

end
end Three.SixField
