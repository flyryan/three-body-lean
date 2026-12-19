import FamilyAll

/-! One rotation of a prime family, whether or not a triangle is
present. A sweep drops zero or one in height. Any drop in position
height is bounded by that drop in total height. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {S T U : Set Snapshot} {h : ℝ} {ω ℓ : V ℝ} {D : Phase → Phase}

structure Step (m : Data) (h : ℝ) (ℓ : V ℝ) (S T : Set Snapshot) (n : ℕ∞) : Prop where
  sub : S ⊆ T
  level : T ⊆ m.shell h ℓ
  prime : (cartEquations T).IsPrime
  closed : m.algebraicOnEnergy h T
  persists : m.Persists T
  bound : (cartEquations S).height≤(cartEquations T).height+n
  relative : (positionEquations S).height+(cartEquations T).height≤
    (positionEquations T).height+(cartEquations S).height

lemma Step.trans {n b : ℕ∞} (x : Step m h ℓ S T n) (y : Step m h ℓ T U b) :
    Step m h ℓ S U (n+b) := by
  let a := (cartEquations S).height
  let c := (cartEquations T).height
  let d := (cartEquations U).height
  let p := (positionEquations S).height
  let q := (positionEquations T).height
  let r := (positionEquations U).height
  refine ⟨x.sub.trans y.sub,y.level,y.prime,y.closed,y.persists,?_,?_⟩
  · exact x.bound.trans ((add_le_add_left y.bound n).trans_eq (by ac_rfl))
  apply (ENat.add_le_add_iff_right (Ideal.height_ne_top x.prime.ne_top)).mp
  calc
    p+d+c = p+c+d := by ac_rfl
    _ ≤ q+a+d := add_le_add_left x.relative _
    _ = q+d+a := by ac_rfl
    _ ≤ r+c+a := add_le_add_left y.relative _
    _ = r+a+c := by ac_rfl

theorem step (a : m.Spin ω D) (s : S ⊆ m.shell h ℓ) (b : ω ×₃ ℓ=0)
    (p : (cartEquations S).IsPrime) (u : m.Persists S) :
    ∃ T, Step m h ℓ S T 1 ∧ equationsOf T=core a.change.law (equationsOf S) := by
  by_cases z : Maintains D (equationsOf S)
  · have j := equations s
    refine ⟨locus m S,⟨sub s,level s,by rwa [cart s],closed s,persists s u,?_,?_⟩,
      j.trans (le_antisymm (maximal _ le_rfl z) (core_le _ _))⟩
    · rw [cart s];exact le_self_add
    rw [cart s,Tilt.proj_eq (m:=m) (S:=locus m S) (fun _ k => k.1),j,
      Tilt.proj_eq (m:=m) (S:=S) (fun _ k => (s k).1)]
  obtain ⟨T,i,l,f,q,t,e,_⟩ := a.extend s b u p z
  have d := level l
  have r := (equations l).trans e
  refine ⟨locus m T,⟨i.trans (sub l),d,by rwa [cart l],closed l,persists l f,?_,?_⟩,r⟩
  · rw [cart l,t]
  by_cases v : positionEquations (locus m T)=positionEquations S
  · rw [v,cart l,t,←add_assoc];exact le_self_add
  rw [Pos.height a s p d r v,cart l,t]
  exact le_of_eq (by ac_rfl)

end
end Three.RealPhase.Data.Family
