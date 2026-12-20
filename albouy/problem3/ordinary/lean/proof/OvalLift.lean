import OvalArrange

/-! Each new velocity column can be specified by any polynomial vector field that is parallel to its position column on the given set. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {t : Edge}


variable {q u v : Triple}

def Reach (S : Set Snapshot) (t : Edge) (r : Snapshot) (v : Triple) :=
  ∀ j, ∃ d : V Phase,
    (∀ x∈S, Axial.axis t j x.1.pair ×₃ (observe (relative x) ∘ d)=0) ∧
    observe (relative r) ∘ d=Axial.axis t j v.pair

lemma lift [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (a : Axes t S) (i : r∈S) (k : Reach S t r v) : Path φ r v t := by
  unfold Reach at k
  choose d e y using k
  have z (j) : Together φ (observe (relative r)) (φ ∘ d j) (Axial.axis t j v.pair) := by
    rw [←y]
    exact Together.same _ _ _
  have l : RingHom.ker φ≤RingHom.ker (observe (relative r)) := by
    rw [w.kernel]
    exact fun _ f => f _ (Set.mem_image_of_mem relative i)
  refine ⟨arrange t (φ ∘ d false) (φ ∘ d true),?_,?_⟩
  · intro j
    rw [arranged t (fun j => φ ∘ d j)]
    have u : direction φ t j ×₃ (φ ∘ d j)=0 := by
      apply w.cross
      intro x b
      rw [hom,read_q (w.valid _ b)]
      exact e j x b
    exact Symmetry.Gram.Coordinates.proportional u (Umbilic.pos (a.nz w j)).ne'
  have o := arrangePair l t (z false) (z true)
  rwa [joinAxes] at o

theorem replace (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : Axes t S) (n : ¬algebraicRates S) (c : m.algebraicOnEnergy h S)
    (i : (q,u)∈S) (z : Reach S t (q,u) v)
    (x : m.Centered v) (k : m.kinetic v=m.kinetic u) : (q,v)∈S := by
  obtain ⟨U,e,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,e⟩
  exact member w a n c i (lift w a i z) x k

end
end Three.Oval
