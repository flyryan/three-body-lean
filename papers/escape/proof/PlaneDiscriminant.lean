import PlanarDerivatives

/-! Move Y along an edge distinct from the marked direction.
This keeps all three edge slopes nonzero, separates their zeros,
and detects the fourth square class simultaneously. -/
namespace Three.ZPlane.Body
noncomputable section
open SquareClasses
variable {K : Type*} [Field K] {P : Body K} {B : Subring K}
  {D : K → K} {k : Fin 3}

lemma Step.cuts (g : P.Good) (h : P.Step D 0 0 (P.a k) (P.b k)) :
    Cuts h.law P.q := by
  apply affine_cuts (x:=P.η) (y:=P.ξ) (u:=fun i => P.dot i k)
    (v:=fun _ => 0) h.law h.minus
    (fun i => by simpa only [mul_zero,add_zero] using h.plus i)
    (fun i => h.zero_dot i k) (fun _ => h.law.zero) (fun i => g.dot i k)
  · intro i j n
    convert mul_ne_zero (g.det i j n) (g.jy k) using 1
    unfold dot η det Jη
    ring
  · intro i j
    rw [zero_mul,sub_zero]
    exact mul_ne_zero (g.dot i k) (g.nx j)
  · intro i; rw [g.sq,mul_comm]

lemma Step.away (g : P.Good) (h : P.Step D 0 0 (P.a k) (P.b k))
    {i : Fin 3} {t : K} (e : P.Jη i+P.det i k*t=0) (j : Fin 3) :
    Away h.law t (P.η j) := by
  apply Away.shift h.law (h.minus j) (h.zero_dot j k)
  intro u
  apply mul_ne_zero (g.dot i j) (g.jy k)
  change P.η j+P.dot j k*t=0 at u
  simp only [dot,det,Jη,η] at e u ⊢
  linear_combination (P.a j*P.a k+P.b j*P.b k)*e-(P.a i*P.b k-P.b i*P.a k)*u

lemma Step.marked [CharZero K] (g : P.Good) (h : P.Step D 0 0 (P.a k) (P.b k))
    (i j : Fin 3) (ne : i≠k) :
    ∃ t, Simple h.law t (P.discr i j) ∧ ∀ w, Away h.law t (P.q w) := by
  let t := -P.Jη i / P.det i k
  have e : P.Jη i+P.det i k*t=0 := by unfold t;field_simp [g.det i k ne];ring
  have a := Simple.shift h.law (h.Jminus i) (h.zero_det i k) e (g.det i k ne)
  have b (w) := h.away g e w
  have c (w) : Away h.law t (P.ξ w) :=
    Away.fixed _ _ (by simpa only [mul_zero,add_zero] using h.plus w) (g.nx w)
  have u : Away h.law t (P.Jξ j) :=
    Away.fixed _ _ (by simpa only [mul_zero,sub_zero] using h.Jplus j) (g.jx j)
  have v : Away h.law t (-4) := Away.fixed _ _ (by
    have x := two h.law
    rw [h.law.neg,show (4:K)=2+2 by norm_num,h.law.add,x,add_zero,neg_zero])
    (by norm_num)
  refine ⟨t,?_,fun w => ?_⟩
  · rw [discr,mul_comm _ (P.Jη i)]
    exact a.mul (((v.mul (c i)).mul (b j)).mul u)
  · rw [g.sq];exact (c w).mul (b w)

theorem Model.nonsquare [CharZero K] (M : P.Model B) (i j : Fin 3) :
    ∀ z, P.discr i j≠z*z := by
  obtain ⟨k,ne⟩ : ∃ k : Fin 3, i≠k := by
    fin_cases i
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
    · exact ⟨0,by decide⟩
  obtain ⟨D,h,r⟩ := M.shift 0 0 (P.a k) (P.b k)
  have g := M.good
  obtain ⟨t,a,b⟩ := h.marked g i j ne
  have s : Indep (track h.law).ratios P.ρ := (h.cuts g).seven
  have f := field_ratios (track h.law)
  have inc := M.generated (h.linear r h.law.zero h.law.zero (h.da k) (h.db k))
  intro z eq
  exact disjoint a (b 0) (b 1) (b 2) f s le_rfl a.ratio ⟨z,inc.span f s z,eq⟩

end
end Three.ZPlane.Body
