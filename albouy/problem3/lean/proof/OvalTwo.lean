import OvalBack

/-! If the height velocity vanishes throughout a fiber, there are at most two velocities, and both occur. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q u v : Triple}


lemma collinear (s : S ⊆ m.shell h ℓ) (b : Axes t S)
    (i : (q,u)∈S) (j : (q,v)∈S) (f : u.pair≠0)
    (x : Axial.H t u.pair=0) (y : Axial.H t v.pair=0) :
    ∃ a : ℝ, v.pair=a • u.pair := by
  obtain ⟨a,l⟩ := tilt_real (base_ne (s i).1 t) (b.held (q,u) i false)
  obtain ⟨c,d⟩ := tilt_real (base_ne (s i).1 t) (b.held (q,v) j false)
  change B t u.pair=a • B t q.pair at l
  change B t v.pair=c • B t q.pair at d
  have k : a≠0 := by
    intro e
    rw [e,zero_smul] at l
    apply f
    apply determines t
    rintro (_|_)
    · exact l
    exact x
  refine ⟨c/a,Stretch.unique (t:=t) ?_ ?_⟩
  · rw [show B t ((c/a) • u.pair)=(c/a) • B t u.pair from Axial.scale _ _ false _,
      l,smul_smul,div_mul_cancel₀ _ k,d]
  rw [show Axial.H t ((c/a) • u.pair)=(c/a) • Axial.H t u.pair from Axial.scale _ _ true _,
    y,x,smul_zero]

lemma signs (a : m.Centered u) (b : m.Centered v) (k : m.kinetic v=m.kinetic u)
    (f : u.pair≠0) {z : ℝ} (e : v.pair=z • u.pair) : v=u ∨ v=back m u := by
  have h := ordinary m b
  rw [k,←ordinary m a,e,coeff,sym,coeff,←mul_assoc,←sq] at h
  have l : z^2=1^2 := by
    rw [one_pow]
    exact mul_right_cancel₀ (positive m (RingHom.id ℝ) f).ne' (h.trans (one_mul _).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp l with j|j
  · exact Or.inl (equality a b (by rw [e,j,one_smul]))
  exact Or.inr (equality (m.body_centered _) b (by rw [e,j,neg_one_smul,reverse_pair]))

theorem onZeroRate (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (f : u.pair≠0)
    (k : ∀ v : Triple, (q,v)∈S → Axial.H t v.pair=0) :
    ∀ v : Triple, (q,v)∈S ↔ v=u ∨ v=back m u := by
  intro v
  constructor
  · intro j
    obtain ⟨z,g⟩ := collinear s a i j f (k u i) (k v j)
    exact signs (s i).1.2.2 (s j).1.2.2 (same (s i) (s j)) f g
  rintro (rfl|rfl)
  · exact i
  exact reverse s p a n c i

end
end Three.Oval
