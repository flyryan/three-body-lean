import AxialRows

/-! Conservation of energy cuts the two-dimensional space of axial changes
to one dimension at a moving state. Any active vertical change spans it. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {φ : Phase →+* E} {Y Z : Phase → E}
  {m : Data} {t : Edge} {w : Bool → V E}

theorem Vertical.multiple [CharZero E] (r : Vertical m φ Y) (z : Vertical m φ Z)
    (p : Along t w (φ ∘ velocity)) (q : Along t w (Z ∘ velocity))
    (s : Along t w (Y ∘ velocity)) (v : φ ∘ velocity≠0) (n : φ m.T≠0)
    (u : Z ∘ velocity≠0) : ∃ k : E, ∀ f, Y f=k*Z f := by
  have a : ∀ c : E, Z ∘ velocity≠c • (φ ∘ velocity) := by
    intro c e
    rw [z.block n e,zero_smul] at e
    exact u e
  obtain ⟨i,j,b⟩ := span p q s v a
  have g : (fun p => Y p-j*Z p) ∘ velocity=i • (φ ∘ velocity) := by
    change Y ∘ velocity-j • (Z ∘ velocity)=_
    rw [b,add_sub_cancel_right]
  have h := r.minus z j
  rw [h.block n g,zero_smul] at g
  exact ⟨j,fun f => sub_eq_zero.mp (h.kill g f)⟩

variable [LinearOrder E] [IsStrictOrderedRing E]
lemma along (k : ∀ j, φ ∘ axis t j position≠0)
    (v : ∀ j, φ ∘ line t j=0) :
    Along t (fun i => φ ∘ axis t i position) (φ ∘ velocity) := by
  intro j
  have n := v j
  rw [line,map_cross,hom φ t j velocity] at n
  exact Symmetry.Gram.Coordinates.proportional n (Umbilic.pos (k j)).ne'

lemma Vertical.along (r : Vertical m φ Y) (k : ∀ j, φ ∘ axis t j position≠0)
    (v : ∀ j, Y ∘ line t j=0) :
    Along t (fun i => φ ∘ axis t i position) (Y ∘ velocity) := by
  intro j
  have n := v j
  rw [line,r.rule.cross3d,diff r.rule,diff r.rule,show Y ∘ position=0 from
    funext r.fixed,zero_axis,zero_cross,zero_add] at n
  exact Symmetry.Gram.Coordinates.proportional n (Umbilic.pos (k j)).ne'

end
end Three.Axial
