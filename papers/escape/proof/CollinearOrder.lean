import CollinearSign

/-! The signs of the three directed edges persist even at exceptional real states. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


def Order (σ : Edge → ℝ) (x : Point) := ∀ j, bearing j x=σ j • bearing .x x

lemma see (w : Ruler.At m h ℓ S φ) (d : Same φ σ) (i : r∈S) :
    Order σ r.1.pair := by
  have e (ψ : Phase →+* E) (j b) :
      ψ (Place.frame j 0 (.inl b))=Place.unit ψ j b := congrFun (readFrame ψ j 0) (.inl b)
  have a (j b) : observe (relative r) (Place.frame j 0 (.inl b))=bearing j r.1.pair b := by
    rw [←shot (w.valid _ i)]
    exact congrFun (readFrame (observe (relative r)) j 0) (.inl b)
  intro j
  funext b
  have z : φ (Place.frame j 0 (.inl b)-sc (σ j)*Place.frame .x 0 (.inl b))=0 := by
    rw [map_sub,map_mul,e,e,d]
    exact sub_self _
  have o := (w.vanishes _).mp z _ (Set.mem_image_of_mem relative i)
  rw [map_sub,map_mul,read_scalar (w.valid _ i),a,a] at o
  exact sub_eq_zero.mp o

lemma actual (w : Ruler.At m h ℓ S φ) (s : Ruler.Straight S) :
    ∃ σ, Signed σ ∧ ∀ r∈S, Order σ r.1.pair := by
  obtain ⟨σ,v,k⟩ := signs w s
  exact ⟨σ,v,fun _ i => see w k i⟩

end
end Three.Collinear
