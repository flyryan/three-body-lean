import SpinChartSource

/-! Evaluation at a finite prime in the original four coordinates. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}


lemma Weights.col (r : Weights P B ι S s b d z a) (i : Fin 4) : s*ι (P.cols i)∈S := by
  fin_cases i
  · exact r.px
  · exact r.pr
  · exact r.py
  · exact r.pd

lemma finite (h : Lift ι b d g D δ) (f : Newton P B w D)
    (r : Weights P B ι S 1 b d z a) (q : Source B P.cols R)
    (k : ∀ x∈R, ι x∈S) : R≤tested ι g S z h.law := by
  apply q.test h f k r.constants
  intro i
  have u := r.col i
  have l := r.rate h f i
  rw [one_mul] at u
  rw [map_one,one_mul] at l
  exact ⟨old g u,l⟩

lemma lower (d : Law δ) (h : z∈S) (m : u∈tested ι g S z d) :
    δ (point ι g u)∈target g S := by
  obtain ⟨_,x,k,e⟩ := m
  rw [e]
  exact (target g S).mul_mem (old g h) k

lemma inv_two (g : UV L →+* F) (h : (2:L)⁻¹∈S) :
    (2:F)⁻¹∈target g S := by
  simpa only [map_inv₀,map_ofNat] using old g h

lemma unit_test [CharZero F] (d : Law δ)
    (h : (2:L)⁻¹∈S) (n : u≠0) (k : ι u∈S) (v : (ι u)⁻¹∈S)
    (j : u*u∈tested ι g S z d) : u∈tested ι g S z d :=
  Locus.order_unit d n (old g k) (inv_two g h)
    (show (point ι g u)⁻¹∈target g S by
      have m := old g v
      rw [map_inv₀] at m
      exact m) j

lemma fixed_scale (g : UV L →+* F) (S : Subring L) (d : Law δ) :
    Multiple (target g S) (pos g 1) (δ (pos g 1)) :=
  ⟨0,Subring.zero_mem _,by rw [map_one,d.one,mul_zero]⟩

end
end Three.Charted
