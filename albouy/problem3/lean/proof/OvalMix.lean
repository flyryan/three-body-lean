import OvalLift

/-! Velocity columns may mix the old position and velocity on their own axis. At a zero altitude this still permits any multiple of the crossing velocity. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {t : Edge}


variable {q u v : Triple}

def Mix (t : Edge) (q u v : Point) :=
  ∀ j, ∃ a b : ℝ,
    Axial.axis t j v=a • Axial.axis t j q + b • Axial.axis t j u

lemma reachable (s : S ⊆ m.shell h ℓ) (a : Axes t S) (i : (q,u)∈S)
    (g : Mix t q.pair u.pair v.pair) : Reach S t (q,u) v := by
  intro j
  obtain ⟨x,y,e⟩ := g j
  let d := sc x • Axial.axis t j position+sc y • Axial.axis t j velocity
  have h (r) (k : r∈S) : observe (relative r) ∘ d=
      x • Axial.axis t j r.1.pair+y • Axial.axis t j r.2.pair := by
    have p := (s k).1
    rw [show d=_ from rfl,map_addv,smap,smap,hom,hom,read_scalar p,read_scalar p,read_q p,read_v p]
  refine ⟨d,?_,(h _ i).trans e.symm⟩
  intro r k
  rw [h r k,cross_sum,cross_scaled,cross_scaled,cross_self,a.held _ k j,smul_zero,smul_zero,zero_add]

theorem mix (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (g : Mix t q.pair u.pair v.pair)
    (x : m.Centered v) (k : m.kinetic v=m.kinetic u) : (q,v)∈S :=
  replace s p a n c i (reachable s a i g) x k

lemma pinned_reach {w : Bool → V ℝ} (s : S ⊆ m.shell h ℓ) (a : pinned t w S)
    (i : r∈S) (g : Along t w v.pair) : Reach S t r v := by
  intro j
  let d := Axial.axis t j v.pair
  have h (x) (k : x∈S) : observe (relative x) ∘ (sc ∘ d)=d :=
    funext fun _ => read_scalar (s k).1 _
  refine ⟨sc ∘ d,?_,h _ i⟩
  intro x k
  obtain ⟨u,l⟩ := a x k j
  obtain ⟨z,b⟩ := g j
  rw [h _ k,l,show d=z • w j from b,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

end
end Three.Oval
