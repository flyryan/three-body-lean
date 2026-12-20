import Impulse

/-! A plane containing the first coordinate axis. We use the first
component of the cross product as a fifth constraint. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial

def planeEq := edgeP .x 1*edgeP .y 2-edgeP .x 2*edgeP .y 1
def minorXY := edgeP .x 0*edgeP .y 1-edgeP .x 1*edgeP .y 0
def radialY := edgeV .y ⋆₃ edgeP .y

lemma regular_chart {F : Type} [Field F] {x y u w a b : V F}
    (l : x ×₃ a + y ×₃ b=0) (t : u ⋆₃ a+w ⋆₃ b=0)
    (h : x 0*y 1-x 1*y 0 ≠ 0) (e : w ⋆₃ y ≠ 0)
    (a0 : a 0=0) (a1 : a 1=0) : a=0 ∧ b=0 := by
  have r := congrArg (fun v : V F => y ⋆₃ v) l
  simp only [dot_add,dot_cycle y x,dot_cycle y y,cross_self,zero_dot,add_zero,dot_zero] at r
  have z : a 2=0 := by
    have k : (x 0*y 1-x 1*y 0)*a 2=0 := by
      simp [cross,dot3,a0,a1] at r
      rcases r with r|r
      · rw [show x 0*y 1-x 1*y 0=0 by linear_combination -r,zero_mul]
      · rw [r,mul_zero]
    exact (mul_eq_zero.mp k).resolve_left h
  have p : a=0 := by funext i;fin_cases i <;> [exact a0;exact a1;exact z]
  rw [p,cross_zero,zero_add] at l
  rw [p,dot_zero,zero_add] at t
  have g := double_cross w y b
  rw [l,cross_zero,t,zero_smul,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at g
  exact ⟨p,(smul_eq_zero.mp g).resolve_left e⟩

namespace Data
variable (m : Data)
def planeSet (h : ℝ) : Set Phase := insert planeEq (insert (m.H-sc h) (m.fixedVector 0))
def chartEntries : Fin 7 → Phase := ![edgeP .x 0,edgeP .x 1,edgeP .x 2,
    edgeP .y 0,edgeP .y 1,m.P₁ 0,m.P₁ 1]
def planeParams : MvPolynomial (Fin 7) ℝ →+* Phase := eval₂Hom sc m.chartEntries

lemma plane_le {P : Ideal Phase} {h : ℝ} : Ideal.span (m.planeSet h) ≤ P ↔
    planeEq ∈ P ∧ m.joint h 0≤P := by
  rw [planeSet,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem]
  exact Iff.rfl

lemma plane_count (h) : (m.planeSet h).encard≤5 :=
  le_trans (Set.encard_insert_le _ _) (add_le_add_left (m.joint_count h 0) _)

lemma plane_upper {P : Ideal Phase} {h} (k : P∈(Ideal.span (m.planeSet h)).minimalPrimes) :
    P.height≤5 := by
  let := phase_noetherian
  exact le_trans (Ideal.height_le_encard_of_mem_minimalPrimes_span k) (m.plane_count h)

lemma plane_D {h} (r) (k : r∈m.planeSet h) : r=planeEq ∨ m.derivative r=0 := by
  rcases k with k|k
  · exact Or.inl k
  right
  rcases k with k|⟨i,k⟩
  · rw [k,m.law.sub,m.D_H,m.dsc,sub_self]
  · rw [←k,m.law.sub,m.D_L,m.dsc,sub_self]

lemma plane_controls {E : Type} [Field E] {φ : Phase →+* E} (h : ℝ)
    (x : φ (edgeP .x 1) ≠ 0) (r : φ minorXY ≠ 0) (e : φ radialY ≠ 0) :
    Controls m.planeParams (m.planeSet h) φ := by
  intro F _ _ j Z d sub params R
  have nz (f) (n : φ f≠0) : j f≠0 := fun g => n (sub (show f ∈ RingHom.ker j from g))
  have c (a) : Z (sc a)=0 := by
    have t := params (C a)
    rwa [planeParams,eval₂Hom_C] at t
  have v (i) : Z (m.chartEntries i)=0 := by
    have t := params (X i)
    simpa [planeParams] using t
  have a (i) : Z (edgeP .x i)=0 := by fin_cases i <;> [exact v 0;exact v 1;exact v 2]
  have b (i) : Z (edgeP .y i)=0 := by
    have g := R planeEq (Set.mem_insert _ _)
    have u : Z (edgeP .y 1)=0 := v 4
    rw [planeEq,d.sub,d.mul,d.mul,a,a,u,zero_mul,zero_mul,mul_zero,zero_add,zero_add,
      sub_zero] at g
    fin_cases i
    · exact v 3
    · exact u
    · exact (mul_eq_zero.mp g).resolve_left (nz _ x)
  have q (i) : Z (position i)=0 := by cases i with | inl i => exact a i | inr i => exact b i
  have T := R (m.H-sc h) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [d.sub,c,sub_zero,m.variation_H d c q] at T
  have Lz : Z ∘ m.L=0 := by
    funext i
    have k := R _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (show m.L i-sc ((0:V ℝ) i)∈m.fixedVector 0 from Set.mem_range_self i)))
    rw [d.sub,c,sub_zero] at k
    exact k
  rw [m.variation_L d q] at Lz
  have n := nz _ r
  have o := nz _ e
  rw [minorXY,map_sub,map_mul,map_mul] at n
  rw [radialY,map_dot] at o
  obtain ⟨p1,p2⟩ := regular_chart Lz T n o (v 5) (v 6)
  have A := m.dve_one d c
  have B := m.dve_two d c
  rw [p1,p2,smul_zero,smul_zero,sub_zero] at A B
  apply determined d c q
  rintro (i|i)
  · exact congrFun A i
  · exact congrFun B i

#print axioms plane_controls
end Data
end
end Three.RealPhase
