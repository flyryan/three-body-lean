import EqualOrbitConstants

/-! Specializing the first edge determines the second through a linear relation in the directed normal. -/
namespace Three.EqualOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Ruler LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


variable {l : Place.Link (scalar φ) (scalar φ)} {j : V ℝ}

lemma column [CharZero E] (q : Idx → Phase) (b : Point)
    (p : l.vec (φ ∘ x q) (scalar φ ∘ x b))
    (a : (scalar φ ∘ j) ×₃ (φ ∘ x q)=φ ∘ x q+φ ∘ y q+φ ∘ y q)
    (e : j ×₃ x b=x b+y b+y b) :
    l.vec (φ ∘ q) (scalar φ ∘ b) := by
  have h : l.vec (scalar φ ∘ j) (scalar φ ∘ j):=fun i=>l.const (j i)
  have g:=Hodograph.link_cross h p
  rw [a,←map_cross,e] at g
  rintro (i|i)
  · exact p _
  have w:=l.div (l.sub (g i) (p i)) l.two (two_ne_zero (α:=E))
  simp only [Pi.add_apply,Function.comp_apply,map_add] at w
  have reduce (u v : E) : (u+v+v-u)/2=v:=by ring
  rw [reduce,reduce] at w
  exact w

theorem accept [CharZero E] (w : Ruler.At m h ℓ S φ)
    (p : m.Persists S) (a : ∀ z∈S,Target m r z) (i : Target m r b)
    (q : l.vec (φ ∘ X) (scalar φ ∘ x b.1.pair))
    (v : l.vec (φ ∘ LineKepler.U) (scalar φ ∘ x b.2.pair))
    (z : l.rel (φ R) (scalar φ (radius b))) :
    RingHom.ker φ ≤ RingHom.ker (observe (relative b)) := by
  have y : IsoSample.Equal S:=fun u j=>(a u j).lengths
  have n : φ ∘ EqualFrame.lift=scalar φ ∘ EqualFrame.axisAt r :=
    vector_at w _ _ fun u j=>(EqualFrame.read (a u j).valid).trans (a u j).orient.1
  obtain ⟨D,d,f⟩:=w.flow p
  obtain ⟨_,k,g⟩:=EqualFrame.fixed (EqualFrame.record w p y) d f
  rw [n] at k g
  have b₀ : RingHom.ker φ ≤ RingHom.ker ((scalar φ).comp (observe (relative b))) := by
    apply LineFiber.transfer (l:=l)
    · intro x
      rw [RingHom.comp_apply,read_scalar i.valid]
    · change l.vec (φ ∘ position) (scalar φ ∘ (observe (relative b) ∘ position))
      rw [Axial.read_q i.valid]
      exact column _ _ q k i.orient.2.1
    · change l.vec (φ ∘ velocity) (scalar φ ∘ (observe (relative b) ∘ velocity))
      rw [Axial.read_v i.valid]
      exact column _ _ v g i.orient.2.2
    intro e
    rw [roots w y e .x,RingHom.comp_apply (scalar φ),Jacobi.root_value i.valid,i.lengths e .x,
      b.1.dist_x]
    exact z
  intro o u
  exact (map_eq_zero_iff (scalar φ) (scalar φ).injective).mp (b₀ u)

end
end Three.EqualOrbit
