import PlaceOpen

/-! Nearby positions along the current velocity test algebraic tangency. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ}

open Filter Topology


open MvPolynomial

lemma moving (i : m.Valid r) (e : m.energy r.1 r.2=h) (n : r.2.pair≠0) :
    ∀ᶠ a : ℝ in 𝓝 0, Room m h (r.1.pair+a • r.2.pair) := by
  apply open_room (r.1.admissible.mpr i.1)
  rw [←e,m.centered_body i.2.1,Data.energy,sub_add_cancel]
  exact lt_of_le_of_ne (Place.kinetic _ _) (fun f => n (Axial.zero_kinetic f.symm))

lemma touch {p : R} (e : ∀ᶠ a : ℝ in 𝓝 0, eval (r.1.pair+a • r.2.pair) p=0) :
    Axial.linear p r=0 := by
  have w := directional r.1.pair r.2.pair p
  have g : (fun a : ℝ => eval (r.1.pair+a • r.2.pair) p) =ᶠ[𝓝 0] fun _ => (0:ℝ) := e
  have k := w.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq g)
  rw [derivVec,map_sum] at k
  apply Eq.trans _ k
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,Function.comp_apply,eval_C,mul_comm]

lemma contact (s : S ⊆ m.shell h 0)
    (x : ∀ r∈S, ∀ᶠ a : ℝ in 𝓝 0, Room m h (r.1.pair+a • r.2.pair) →
      ∃ v : Triple, (m.body (r.1.pair+a • r.2.pair),v)∈S) : tangent S := by
  intro f i r l
  by_cases z : r.2.pair=0
  · apply Stretch.contact
    intro a
    rw [z,smul_zero,add_zero]
    exact i r l
  apply touch
  filter_upwards [moving (s l).1 (s l).2.1 z,x r l] with a w y
  obtain ⟨v,j⟩ := y w
  have t := i _ j
  dsimp only at t
  rwa [body_pair] at t

end
end Three.Place
