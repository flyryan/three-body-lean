import Leading
import Localize
/-! If the top degree of every integral has all the infinitesimal
symmetries of the leading forms of the prescribed integrals, a
preserved principal equation must divide one of the prescribed
integrals. Nothing is assumed about a finite generating set of all
integrals. -/
namespace Three
noncomputable section
open MvPolynomial

variable {K : Type*} [Field K] {P : Cover K} {D : Poly K → Poly K}
    {S L : Subring (Poly K)}

/-- Test all bounds, including estimates that are not attained.
This includes the zero polynomial convention automatically. -/
def Silent (S : Subring (Poly K)) (Y : Poly K → Poly K) :=
  ∀ p∈S, ∀ n, p.totalDegree≤n → Y (HC n p)=0

theorem filter_test [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ a∈P.base, D (C a)=0)
    (c : ∀ a∈P.base, C a∈S) (incl : S≤L)
    (f J : Poly K) (nj : J≠0) (dv : f ∣ J) (hj : J∈L)
    (dense : ∀ a∈S, f ∣ a → a=0) :
    ∃ Y : Poly K → Poly K, Law Y ∧ Silent S Y ∧
      ∃ p∈L, p≠0 ∧ Y (HC p.totalDegree p)≠0 := by
  obtain ⟨Z,z,⟨n,uniform⟩,zs,nz,le⟩ := detect d dc S c f J nj dv dense
  obtain ⟨s,shift,p,hp,np,top⟩ :=
    initial_witness z ⟨n,fun a _ => uniform a⟩ hj nz le
  obtain ⟨U,u,atU⟩ := Pieces.leading z shift
  have silent (a) (ha : a∈S) (m) (h : a.totalDegree≤m) :
      U (inc K (HC m a))=0 := by
    rw [atU a (incl ha) m h,zs a ha];simp [HC]
  have fixed (a) (ha : a∈P.base) : U (inc K (C a))=0 := by
    simpa [HC,homogeneousComponent_zero] using silent _ (c a ha) 0 (totalDegree_C a).le
  obtain ⟨Y,y,_,b,nb,eq⟩ := clear_law d dc u fixed
  refine ⟨Y,y,?_,p,hp,np,?_⟩
  · intro a ha m h
    apply inc_inj K
    rw [eq,silent a ha m h,mul_zero,map_zero]
  · intro e
    have bad := eq (HC p.totalDegree p)
    rw [atU p hp _ le_rfl,←map_mul,e] at bad
    exact mul_ne_zero nb top (inc_inj K bad.symm)

theorem filter_reduce [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ a∈P.base, D (C a)=0)
    (c : ∀ a∈P.base, C a∈S) (incl : S≤L)
    (f J : Poly K) (nj : J≠0) (dv : f ∣ J) (hj : J∈L)
    (test : ∀ Y, Law Y → Silent S Y → ∀ p∈L, p≠0 → Y (HC p.totalDegree p)=0) :
    ∃ a∈S, a≠0 ∧ f ∣ a := by
  by_contra! h
  obtain ⟨Y,y,ys,p,hp,np,top⟩ :=
    filter_test d dc c incl f J nj dv hj (fun a ha v => by_contra fun n => h a ha n v)
  exact top (test Y y ys p hp np)

lemma Silent.constants {Y : Poly K → Poly K} (h : Silent S Y)
    (c : ∀ a∈P.base, C a∈S) (a) (ha : a∈P.base) : Y (C a)=0 := by
  simpa [HC,homogeneousComponent_zero] using h _ (c a ha) 0 (totalDegree_C a).le

#print axioms filter_reduce
end
end Three
