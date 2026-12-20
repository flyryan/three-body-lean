import SpinAxisForce

/-! The same choice of nonrotating axis works at each actual state. -/
namespace Three.SpinAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


def Pair (t : Edge) (r : Snapshot) :=
  Orth (Axial.B t r.1.pair) (Axial.B t r.2.pair) (Axial.H t r.1.pair) (Axial.H t r.2.pair)

def Fixed (t : Edge) (i : Bool) (r : Snapshot) :=
  Axial.axis t i r.1.pair ×₃ Axial.axis t i r.2.pair=0

variable (w : Ruler.At m h ℓ S φ)
include w

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma read_pair (k : r∈S)
    (p : Orth (axis t false (φ ∘ position)) (axis t false (φ ∘ velocity))
      (axis t true (φ ∘ position)) (axis t true (φ ∘ velocity))) : Pair t r := by
  have h (Q U : Idx → Phase)
      (e : axis t false (φ ∘ Q) ⋆₃ axis t true (φ ∘ U)=0) :
      axis t false (observe (relative r) ∘ Q) ⋆₃ axis t true (observe (relative r) ∘ U)=0 := by
    rw [←Axial.hom,←Axial.hom,←map_dot,value w] at e
    rw [←Axial.hom,←Axial.hom,←map_dot]
    exact e _ k
  have a := h _ _ p.xy
  have b := h _ _ p.uy
  have c := h _ _ p.xv
  have d := h _ _ p.uv
  simp only [read_q (w.valid r k),read_v (w.valid r k)] at a b c d
  exact ⟨a,b,c,d⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma read_line (t : Edge) (i : Bool)
    (j : axis t i (φ ∘ position) ×₃ axis t i (φ ∘ velocity)=0) :
    ∀ r∈S, Fixed t i r := by
  rw [←Axial.hom,←Axial.hom,←map_cross,vector w] at j
  intro r k
  have v := j r k
  rw [map_cross,Axial.hom,Axial.hom,read_q (w.valid r k),read_v (w.valid r k)] at v
  exact v

theorem all (n : ∃ r∈S, area r≠0) (p : Match m t S)
    (l : Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z) :
    (∀ r∈S, Pair t r) ∧ ∃ i, ∀ r∈S, Fixed t i r := by
  have a := generic w n p l
  refine ⟨fun _ k => read_pair w k a,?_⟩
  rcases a.one_line with j|j
  · exact ⟨false,read_line w t false j⟩
  exact ⟨true,read_line w t true j⟩

end
end Three.SpinAxis
