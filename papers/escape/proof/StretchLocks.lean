import StretchDirections

/-! If both axes are active at the seed, the same two fixed lines carry the positions at every member of the hull. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open Trace MvPolynomial
def pinned (t : Edge) (w : Bool → V ℝ) (S : Set Snapshot) :=
  ∀ x∈S, Along t w x.1.pair

def axisLin (t : Edge) (j : Bool) (w : V ℝ) (i l : Fin 3) : R :=
  C (w i)*Axial.axis t j X l-C (w l)*Axial.axis t j X i

lemma readLin (w : V ℝ) (q : Point) (i l) :
    eval q (axisLin t j w i l)=w i*Axial.axis t j q l-w l*Axial.axis t j q i := by
  have u (a) : eval q (Axial.axis t j X a)=Axial.axis t j q a :=
    congrFun ((hom (eval q) t j X).trans (by rw [show eval q ∘ (X : Idx → R)=q
      from funext eval_X])) a
  rw [axisLin,map_sub,map_mul,map_mul,eval_C,eval_C,u,u]

lemma ofRows {w v : V ℝ} {i : Fin 3}
    (n : w i≠0) (a : ∀ l, w i*v l-w l*v i=0) : ∃ x : ℝ, v=x • w := by
  refine ⟨v i/w i,funext (fun l => mul_left_cancel₀ n ?_)⟩
  rw [Pi.smul_apply,smul_eq_mul,←mul_assoc,mul_div_cancel₀ _ n,mul_comm (v i)]
  exact sub_eq_zero.mp (a l)

lemma Axes.pinned (b : Axes t S) (v : ∀ x∈S, m.Valid x) (s : r∈S)
    (k : equationsOf S=Trace.ideal m r) (n : ∀ j, Axial.axis t j r.1.pair≠0) :
    Stretch.pinned t (fun j => Axial.axis t j r.1.pair) S := by
  intro x e j
  obtain ⟨i,u⟩ := Function.ne_iff.mp (n j)
  apply ofRows (show Axial.axis t j r.1.pair i≠0 from u)
  intro l
  have a := b.hold v s k u l _ (Set.mem_image_of_mem relative e)
  have y (a) : observe (relative x) (Axial.axis t j position a)=Axial.axis t j x.1.pair a :=
    congrFun ((hom _ _ _ _).trans (by rw [read_q (v x e)])) a
  rw [map_sub,map_mul,map_mul,read_scalar (v x e),read_scalar (v x e),y,y] at a
  exact a

end
end Three.Stretch
