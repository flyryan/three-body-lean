import OvalMany

/-! Every admissible velocity occurs together with its negative. The two coincide only at rest. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


def back (m : Data) (u : Triple) := m.body (-u.pair)

lemma reverse_pair (m : Data) (u : Triple) : (back m u).pair= -u.pair := body_pair _ _

lemma separate (m : Data) (a : u.pair≠0) : back m u≠u := by
  intro e
  have k := congrArg Triple.pair e
  rw [reverse_pair] at k
  apply a
  funext i
  have y := congrFun k i
  rw [Pi.neg_apply] at y
  change u.pair i=0
  linarith

lemma sameK (m : Data) (a : m.Centered u) : m.kinetic (back m u)=m.kinetic u := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero m.mass_pos.ne')
  rw [←ordinary m (show m.Centered (back m u) from m.body_centered _),←ordinary m a,
    reverse_pair,←neg_one_smul ℝ u.pair,coeff,sym,coeff]
  ring

lemma reverse (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) : (q,back m u)∈S := by
  refine mix s p a n c i ?_ (body_centered _ _) (sameK m (s i).1.2.2)
  intro j
  exact ⟨0,-1,by rw [reverse_pair,←neg_one_smul ℝ u.pair,Axial.scale,zero_smul,zero_add]⟩

lemma equality (a : m.Centered u) (b : m.Centered v) (x : v.pair=u.pair) : v=u :=
  (m.centered_body b).symm.trans ((congrArg m.body x).trans (m.centered_body a))

lemma still (s : S ⊆ m.shell h ℓ) (i : (q,u)∈S) (a : u.pair=0) :
    ∀ v, (q,v)∈S ↔ v=u := by
  intro v
  refine ⟨fun b => ?_,by rintro rfl;exact i⟩
  have f := (s i).1.2.2
  have j := (s b).1.2.2
  apply equality f j
  have e := (ordinary m f).symm
  rw [a,weight] at e
  have k (t : Edge) : B t (0:Point)=0 := zero_axis t false
  simp only [k,zero_dot,mul_zero,zero_add] at e
  have y : m.kinetic v=0 := (same (s i) (s b)).trans
    ((mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero m.mass_pos.ne'))
  exact (zero_kinetic y).trans a.symm

end
end Three.Oval
