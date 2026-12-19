import Expose

/-! Degree of a cofactor on a hypersurface, including the two
components at infinity of the product relation. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {F H B P p a q b : Poly E}
    {Y : Poly E → Poly E}

structure Face (F P B : Poly E) : Prop where
  prime : Prime P
  divides : P∣headForm F
  expose (p : Poly E) : ¬F∣p →
    ∃ n : ℕ, ∃ q, cut F q=cut F (B^n*p) ∧ ¬P∣headForm q

lemma Branch.face (d : Branch F H B) : Face F (headForm H) B :=
  ⟨d.reduced,d.top,fun _ u => d.expose u⟩

lemma single_face (d : 0<F.totalDegree) (k : Prime (headForm F)) : Face F (headForm F) 1 := by
  refine ⟨k,dvd_refl _,?_⟩
  intro p u
  obtain ⟨q,e,m⟩ := least_lift F p
  have n : q≠0 := by
    intro t
    exact u (cut_zero.mp (by rw [←e,t,map_zero]))
  exact ⟨0,q,by rw [pow_zero,one_mul];exact e,m.top d n⟩

def Cofactor (Y : Poly E → Poly E) (F p a : Poly E) :=
  cut F (Y p)=cut F (a*p)

lemma Cofactor.move (k : Cofactor Y F p a) (d : Law Y) (t : F∣Y F)
    (z : Y B=0) {n : ℕ} (s : cut F q=cut F (B^n*p)) (b0 : cut F b=cut F a) :
    Cofactor Y F q b := by
  obtain ⟨X,l⟩ := project_cut d t
  have h : Y (B^n)=0 := by
    cases n with
    | zero => rw [pow_zero,d.one]
    | succ i => rw [powerD d,z,mul_zero]
  unfold Cofactor at *
  rw [←l.agree,s,l.agree,prodD d,h,zero_mul,zero_add,map_mul,k,map_mul,
    map_mul _ b,b0,s,map_mul _ (B^n),mul_left_comm]

lemma nz_of_head {P q : Poly E} (u : ¬P∣headForm q) : q≠0 := by
  rintro rfl
  exact u (by rw [headForm,HC,map_zero];exact dvd_zero _)

lemma Face.small (v : Face F P B) (d : Law Y) (t : F∣Y F)
    (z : Y B=0) (le : ∀ y, (Y y).totalDegree≤y.totalDegree+1)
    (k : Cofactor Y F p a) (u : ¬F∣p) (n : ¬P∣headForm a) : a.totalDegree≤1 := by
  obtain ⟨i,q,e,y⟩ := v.expose _ u
  have s := product_leading v.prime v.divides n y (nz_of_head n) (nz_of_head y)
  have g := (s _ (k.move d t z e rfl)).trans (le _)
  rw [totalDegree_mul_of_isDomain (nz_of_head n) (nz_of_head y)] at g
  omega

lemma Branch.degree_bound (d : Branch F H B) (r : Branch F B H)
    (l : Law Y) (t : F∣Y F) (z : Y B=0) (g : Y H=0)
    (le : ∀ y, (Y y).totalDegree≤y.totalDegree+1) (k : Cofactor Y F p a)
    (u : ¬F∣p) (v : MinimalLift F a) : a.totalDegree≤1 := by
  by_cases n : headForm H∣headForm a
  · by_cases m : headForm B∣headForm a
    · by_cases h : a=0
      · simp [h]
      exfalso
      apply v.top (by rw [d.dominant.1];decide) h
      obtain ⟨q,e⟩ := n
      rw [d.dominant.2,e]
      rw [e] at m
      exact mul_dvd_mul_left _ ((r.reduced.dvd_or_dvd m).resolve_left r.distinct)
    · exact r.face.small l t g le k u m
  · exact d.face.small l t z le k u n

lemma single_degree_bound (l : Law Y) (t : F∣Y F)
    (le : ∀ y, (Y y).totalDegree≤y.totalDegree+1) (k : Cofactor Y F p a)
    (u : ¬F∣p) (v : MinimalLift F a) (d : 0<F.totalDegree) (j : Prime (headForm F)) :
    a.totalDegree≤1 := by
  by_cases n : a=0
  · simp [n]
  exact (single_face d j).small l t l.one le k u (v.top d n)

lemma Cofactor.replace (h : Cofactor Y F p a) (e : cut F b=cut F a) :
    Cofactor Y F p b := by
  unfold Cofactor at *
  rw [h,map_mul,map_mul,e]
#print axioms Branch.degree_bound
end
end Three
