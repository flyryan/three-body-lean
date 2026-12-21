module

public import LinePairs.Balance

@[expose] public section
namespace LinePairs
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineMarks Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open Polynomial

def chart (f : Biv K) (q : K[X]) := ∑ i ∈ range 10, (f.coeff i).comp q * X^i

omit [CharZero K] in
lemma along_chart {f : Biv K} (h : Cap 18 f) (q : K[X]) (r : K) :
    eval r (chart f q) = evaluate r (eval r q) f := by
  have t : f.natDegree < 10 := (baseDegree (n:=9) h (by decide)).trans_lt (by decide)
  rw [chart,←along]
  have a : (atColumn (eval r q) f).natDegree < 10 :=
    (Polynomial.natDegree_map_le).trans_lt t
  rw [eval_eq_sum_range' a,←coe_evalRingHom,map_sum]
  refine sum_congr rfl fun i _=>?_
  rw [map_mul,map_pow,coe_evalRingHom,eval_comp,eval_X,atColumn,
    coeff_map,coe_evalRingHom]

omit [CharZero K] in
lemma degree_chart {f : Biv K} (h : Cap 18 f) {q : K[X]} (u : q.natDegree≤2) :
    (chart f q).natDegree≤18 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i a
  have b := mem_range.mp a
  have e : (f.coeff i).natDegree ≤ (9-i) := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j m
    exact h i j (by omega)
  refine natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_comp_le.trans (Nat.mul_le_mul e u)) (natDegree_X_pow_le _)
      |>.trans (by omega))

def Bound (d : Table I K) (b : ℕ) : Prop :=
  ∃ s : Finset (K × K),s.card ≤ b ∧ ∀ r w, Accepts d r w → (r,w) ∈ s

lemma graph (i : I) (h : Data p d) (a : Admissible p) (q : K[X]) (u : q.natDegree≤2)
    (v : ∀ r w,Accepts d r w → w=eval r q) : Bound d 18 := by
  classical
  obtain ⟨n,l,g,c⟩ := at_height i h a.nonzero a.live (eval 0 q)
  have f : Cap 18 (screen d n) := (degrees d n).raise (by omega)
  rw [←along_chart f] at c
  have e : chart (screen d n) q≠0 := by
    intro y
    rw [y,eval_zero] at c
    exact c rfl
  obtain ⟨s,t,r⟩ := cap_roots e (degree_chart f u)
  refine ⟨s.image (fun z=>(z,eval z q)),card_image_le.trans t,?_⟩
  intro x w y
  have l0:=v x w y
  subst w
  exact mem_image.mpr ⟨x,r x (by rw [along_chart f]; exact y n l g),rfl⟩

end

end LinePairs
