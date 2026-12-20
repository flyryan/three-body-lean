import SpinRatesFinal

/-! A nonempty polynomial condition on a prime piece survives restriction to any dense open set of positions. -/
namespace Three.ManyRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S T : Set Snapshot} {r : Snapshot}
  {q v : Triple} {P : Ideal CartesianRing} {f : CartesianRing} {g a : R}
  {W : Finset (Ideal CartesianRing)}


def visible (f : CartesianRing) (g : R) (S : Set Snapshot) : Prop :=
  ∃ r∈S, eval (cartVars r) f≠0 ∧ eval r.1.pair g≠0

def slice (f : CartesianRing) (S : Set Snapshot) (q : Triple) : Set Triple :=
  {v | (q,v)∈S ∧ eval (cartVars (q,v)) f≠0}

def large (f : CartesianRing) (S : Set Snapshot) : Prop :=
  ∀ q, (slice f S q).Nonempty → (slice f S q).Infinite

lemma product (r : Snapshot) (f : CartesianRing) (g : R) :
    eval (cartVars r) (f*rename Sum.inr g)=eval (cartVars r) f*eval r.1.pair g := by
  rw [map_mul,eval_rename]
  rfl

lemma visible_iff :
    visible f g S ↔ f*rename Sum.inr g∉cartEquations S := by
  rw [cart_iff]
  constructor
  · rintro ⟨r,k,u,v⟩ e
    apply mul_ne_zero u v
    rw [←product,e _ k]
  intro h
  by_contra b
  apply h
  intro r k
  rw [product]
  by_cases u : eval (cartVars r) f=0
  · exact mul_eq_zero_of_left u _
  exact mul_eq_zero_of_right _ (by by_contra z; exact b ⟨r,k,u,z⟩)

lemma focus (p : (cartEquations T).IsPrime)
    (e : visible f g T) (y : a∉positionEquations T) : visible f (g*a) T := by
  have j : (rename Sum.inr a : CartesianRing)∉cartEquations T := by
    intro k
    apply y
    intro r l
    have t := k r l
    rw [eval_rename] at t
    exact t
  rw [visible_iff,map_mul,←mul_assoc]
  exact p.mul_notMem (visible_iff.mp e) j

lemma widen (x : T ⊆ S) (e : visible f g T) : visible f g S := by
  obtain ⟨r,k,y,z⟩ := e
  exact ⟨r,x k,y,z⟩

end
end Three.ManyRates
