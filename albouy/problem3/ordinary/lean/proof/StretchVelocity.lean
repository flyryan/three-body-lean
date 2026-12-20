import StretchLower

/-! Time differentiation of a pinned direction fixes velocity even at zero altitude. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
variable {w : Bool → V ℝ}

lemma pinned.speeds (b : pinned t w S) (n : ∀ j, w j≠0)
    (v : ∀ x∈S, m.Valid x) (h : m.Invariant (equationsOf S)) (a : r∈S) :
    Along t w r.2.pair := by
  intro j
  obtain ⟨i,u⟩ := Function.ne_iff.mp (n j)
  apply ofRows (show w j i≠0 from u)
  intro l
  have e := b.rows j i l
  rw [Tilt.proj_eq v] at e
  have g : m.derivative (embedQ (axisLin t j (w j) i l))∈equationsOf S := h _ e
  have k := g _ (Set.mem_image_of_mem relative a)
  have d (b) : m.derivative (Axial.axis t j position b)=Axial.axis t j velocity b :=
    congrFun ((diff m.law t j position).trans (by rw [show m.derivative ∘ position=velocity
      from funext m.Dq])) b
  have y (b) : observe (relative r) (Axial.axis t j velocity b)=Axial.axis t j r.2.pair b :=
    congrFun ((hom _ _ _ _).trans (by rw [read_v (v r a)])) b
  have x (b) : embedQ (Axial.axis t j X b)=Axial.axis t j position b :=
    congrFun (hom embedQ t j X) b
  rw [axisLin,map_sub,map_mul,map_mul,x,x] at k
  change observe (relative r) (m.derivative (sc (w j i)*Axial.axis t j position l-
    sc (w j l)*Axial.axis t j position i))=0 at k
  rw [m.law.sub,prodD m.law,prodD m.law,m.dsc,m.dsc,d,d,zero_mul,zero_mul,
    zero_add,zero_add,map_sub,map_mul,map_mul,read_scalar (v r a),read_scalar (v r a),y,y] at k
  exact k

end
end Three.Stretch
