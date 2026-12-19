import UmbilicBinary

/-! No order is assumed on the residue field. The relation used for
the sign test is first brought back to the ordered field of constants. -/
namespace Three.Umbilic
noncomputable section
open Pole

variable {E : Type} [Field E] {D : E → E} {x a z : V E} {R : Subring E}
  {Q : Ideal R} {m : Model E} {i : I}

lemma Pole.Vanish.common (hx : Members R x) (hz : Members R z) (ha : Members R a)
    (h : z 2=0) (u : Vanish Q ((x-z) 0)) (v : Vanish Q ((x-z) 1)) :
    Vanish Q ((a ⋆₃ x-a ⋆₃ z)^2-(a 2)^2*(x ⋆₃ x-z ⋆₃ z)) := by
  have e : Vanish Q (a ⋆₃ x-a ⋆₃ z-a 2*x 2) := by
    convert (u.lmul (ha 0)).add (v.lmul (ha 1)) using 1
    simp only [dot3,Pi.sub_apply,h];ring
  have f : Vanish Q (x ⋆₃ x-z ⋆₃ z-x 2^2) := by
    convert (u.mul (R.add_mem (hx 0) (hz 0))).add (v.mul (R.add_mem (hx 1) (hz 1))) using 1
    simp only [dot3,Pi.sub_apply,h];ring
  convert (e.mul (R.add_mem (R.sub_mem (ha.dot hx) (ha.dot hz)) (R.mul_mem (ha 2) (hx 2)))).sub
    (f.lmul (R.pow_mem (ha 2) 2)) using 1
  ring

lemma Pole.Vanish.eliminate (s : Site m D i Q) (d : Law D) (h : z 2=0)
    (p : D ∘ z=0) (u : D ∘ a=0) (t : D (a ⋆₃ m.x)=0) (w : D (m.x ⋆₃ m.x)=0)
    (b : Vanish Q ((m.x-z) 0)) (l : Vanish Q ((m.x-z) 1)) :
    (a ⋆₃ m.x-a ⋆₃ z)^2=(a 2)^2*(m.x ⋆₃ m.x-z ⋆₃ z) := by
  have r : Members R z := fun j => s.base _ (congrFun p j)
  have k : Members R a := fun j => s.base _ (congrFun u j)
  apply sub_eq_zero.mp
  apply s.faithful d (Vanish.common s.coord r k h b l)
  rw [d.sub,two d,d.sub,t,applied d u p,prodD d,two d,show D (a 2)=0 from congrFun u 2,
    d.sub,w,applied d p p]
  ring

lemma negative [LinearOrder E] [IsStrictOrderedRing E] (r : x ⋆₃ x<z ⋆₃ z)
    (e : (a ⋆₃ x-a ⋆₃ z)^2=(a 2)^2*(x ⋆₃ x-z ⋆₃ z)) :
    a ⋆₃ x=a ⋆₃ z ∧ a 2=0 := by
  have k : a 2=0 := by
    by_contra n
    have t := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero n) (sub_neg.mpr r)
    exact t.not_ge (e ▸ sq_nonneg (a ⋆₃ x-a ⋆₃ z))
  rw [k,zero_pow (by decide),zero_mul] at e
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp e),k⟩

end
end Three.Umbilic
