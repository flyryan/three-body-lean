import UmbilicCut

/-! If two nonparallel projections and the squared norm are regular,
adjoining one more square root makes the full vector regular. -/
namespace Three.Umbilic.Pole
noncomputable section
open SquareClasses

variable {E : Type} [Field E] {R : Subring E} {t b : E} {D : E → E}
  {a u x : V E}

def Members (R : Subring E) (x : V E) := ∀ i, x i∈R
namespace Members
lemma within (i : Members R x) {S : Subring E} (e : R≤S) : Members S x := fun j => e (i j)
lemma dot (i : Members R a) (j : Members R u) : a ⋆₃ u∈R :=
  R.add_mem (R.add_mem (R.mul_mem (i _) (j _)) (R.mul_mem (i _) (j _))) (R.mul_mem (i _) (j _))
lemma add (i : Members R a) (j : Members R u) : Members R (a+u) :=
  fun k => R.add_mem (i k) (j k)
lemma smul (i : Members R a) (j : b∈R) : Members R (b • a) :=
  fun k => R.mul_mem j (i k)
lemma cross_mem (i : Members R a) (j : Members R u) : Members R (a ×₃ u) := by
  intro k
  fin_cases k <;> exact R.sub_mem (R.mul_mem (i _) (j _)) (R.mul_mem (i _) (j _))
end Members

lemma gram (a u x : V E) :
    ((a ×₃ u) ⋆₃ x)*((a ×₃ u) ⋆₃ x) =
    ((a ×₃ u) ⋆₃ (a ×₃ u))*(x ⋆₃ x) -
    ((a ⋆₃ x)*((u ⋆₃ u)*(a ⋆₃ x)-(u ⋆₃ a)*(u ⋆₃ x))+
      (u ⋆₃ x)*((a ⋆₃ a)*(u ⋆₃ x)-(a ⋆₃ u)*(a ⋆₃ x))) := by
  have k := congrArg (· ⋆₃ x) (spatial_basis a u (a ×₃ u) x)
  rw [mul_dot,add_dot,add_dot,mul_dot,mul_dot,mul_dot,double_cross,cross_double,
    sub_dot,sub_dot,mul_dot,mul_dot,mul_dot,mul_dot] at k
  linear_combination -k

lemma regular_dot (k : Regular D t R) (j : D ∘ x=0) :
    Members R x := fun i => k.1 _ (congrFun j i)

lemma adjoining (k : Regular D t R) (d : Law D) (y : D ∘ a=0) (z : D ∘ u=0)
    (n : (a ×₃ u) ⋆₃ (a ×₃ u)≠0) (p : a ⋆₃ x∈R) (q : u ⋆₃ x∈R)
    (s : x ⋆₃ x∈R) : ∃ T : Subring E, R≤T ∧ Regular D t T ∧ Members T x := by
  let v := a ×₃ u
  have ha := regular_dot k y
  have hu := regular_dot k z
  have hv := ha.cross_mem hu
  have b : (v ⋆₃ x)*(v ⋆₃ x)∈R := by
    rw [show v=a ×₃ u from rfl,gram]
    exact R.sub_mem (R.mul_mem (hv.dot hv) s)
      (R.add_mem
        (R.mul_mem p (R.sub_mem (R.mul_mem (hu.dot hu) p) (R.mul_mem (hu.dot ha) q)))
        (R.mul_mem q (R.sub_mem (R.mul_mem (ha.dot ha) q) (R.mul_mem (ha.dot hu) p))))
  let T := root R (v ⋆₃ x) b
  have i : R≤T := fun _ g => old_mem b g
  have ht : v ⋆₃ x∈T := root_self b
  have w : D ∘ v=0 := by rw [show v=a ×₃ u from rfl,dif_cross d,y,z,zero_cross,cross_zero,zero_add]
  have r : (v ⋆₃ v)⁻¹∈T := i (k.1 _ (killInv d (applied d w w)))
  refine ⟨T,i,extend k b,?_⟩
  rw [←inv_smul_smul₀ (show v ⋆₃ v≠0 from n) x,
    show (v ⋆₃ v) • x=_ from spatial_basis a u v x]
  exact (((((hu.cross_mem hv).smul p).add ((hv.cross_mem ha).smul q)).within i).add
    ((hv.within i).smul ht)).smul r

end
end Three.Umbilic.Pole
