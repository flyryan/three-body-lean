import PlaneRankVary

/-! The position-height-two obstruction in an ordinary common plane. -/
namespace Three.PlaneRank
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Frame RealPhase.Fibre SpinRead MvPolynomial
variable {E : Type} [Field E] [CharZero E] {m : Data} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {S : Set Snapshot} {A : Fibre.Axes E}


lemma choose_axes [IsAlgClosed E] (w : Ruler.At m h ℓ S φ)
    (a : ∃ r∈S, area r≠0) (f : onePlane S) :
    ∃ A : Fibre.Axes E, Aligned A (first φ) (second φ) ∧
      A.n ⋆₃ speed₁ φ=0 ∧ A.n ⋆₃ speed₂ φ=0 := by
  obtain ⟨n,j,b⟩ := f
  let N := scalar φ ∘ n
  have i : N ⋆₃ N≠0 := by
    rw [show N=scalar φ ∘ n from rfl,←map_dot]
    exact (map_ne_zero_iff _ (scalar φ).injective).mpr (norm_positive j).ne'
  obtain ⟨c,t⟩ := Fibre.normalized i
  obtain ⟨A,z⟩ := make_axes t
  have inside (v) (u : v∈columns) : A.n ⋆₃ (φ ∘ v)=0 := by
    have e : φ (Frame.dot n v)=0 := by
      rw [w.vanishes]
      rintro _ ⟨r,x,rfl⟩
      exact (plane_columns (w.valid r x)).mp (b r x) v u
    rw [Frame.dot,map_dot] at e
    rw [z,mul_dot,show N ⋆₃ (φ ∘ v)=0 from e,mul_zero]
  have x : A.n ⋆₃ first φ=0 := inside (edgeP .x) (by simp [columns])
  have y : A.n ⋆₃ second φ=0 := inside (edgeP .y) (by simp [columns])
  refine ⟨A,⟨x,y,?_⟩,inside (edgeV .x) (by simp [columns]),
    inside (edgeV .y) (by simp [columns])⟩
  intro e
  have u := perp_zero (gram w a) ((dot_comm _ _).trans x) ((dot_comm _ _).trans y) e
  exact zero_ne_one (by simpa only [u,zero_dot] using A.nn : (0:E)=1)

lemma exclude_at [IsAlgClosed E] (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : ∃ r∈S, area r≠0)
    (k : (positionEquations S).height≤2) (f : onePlane S) :
    (cartEquations S).height≠(positionEquations S).height+5 := by
  obtain ⟨A,v,b⟩ := choose_axes w a f
  obtain ⟨g,q⟩ := Mix.factor m (scalar φ)
  obtain ⟨F,l,e⟩ := w.flow u
  have r : SpinRead.Record m h ℓ S φ F A g := ⟨w,q,v,l,e,b⟩
  exact r.exclude (variations w p k f a v) p

theorem exclude (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : ∃ r∈S, area r≠0)
    (k : (positionEquations S).height≤2) (f : onePlane S) :
    (cartEquations S).height≠(positionEquations S).height+5 := by
  let P := equationsOf S
  have q : P.IsPrime := (same_prime s).mp p
  apply Three.System.into_closed (A:=Phase ⧸ P)
  intro E _ _ j i
  let φ := j.comp (Ideal.Quotient.mk P)
  let : CharZero E := charZero_into (φ.comp sc)
  have w : Ruler.At m h ℓ S φ := by
    refine ⟨s,?_⟩
    ext x
    rw [RingHom.mem_ker,show φ x=j (Ideal.Quotient.mk P x) from rfl,map_eq_zero_iff j i]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact exclude_at w p u a k f

end
end Three.PlaneRank
