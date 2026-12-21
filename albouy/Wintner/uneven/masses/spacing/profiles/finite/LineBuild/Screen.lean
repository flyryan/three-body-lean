module

public import LineBuild.Unique

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} [Fintype I] {K : Type} [Field K] [CharZero K]
  {d : Table I K} {y z : Flight I K} {r w : K} {p : LineScale.Params K}

/-- Polynomials in r with coefficients in K[w], one for each observation order.
The definition uses the whole recurrence but a single coefficient depends
only on a finite prefix. -/
def screen (d : Table I K) := test (universal d)

def Accepts (d : Table I K) (r w : K) : Prop :=
  ∀ i,6 ≤ i → i ≤ 23 → evaluate r w (screen d i)=0

theorem necessary (i : I) (a : Base d y r w) (h : Data p d)
    (e : r≠0) (v : vol y=0) : Accepts d r w :=
  fun n _ _ =>required a i h e v n

theorem obstruction (i : I) (h : Data p d) (hp : p.n ≠ 0) (v : Live p)
    {E : Type} [Field E] [CharZero E] (g : Polynomial K →+* E) :
    ∃ n, 6 ≤ n ∧ n ≤ 23 ∧ g ((screen d n).coeff 0) ≠ 0 :=
  (built d).no_root i h hp v g

/-- A single test works for every choice of the transverse scale at any
fixed height unless the transverse argument hits one of its roots.
The chosen order can depend on the height. -/
theorem at_height (i : I) (h : Data p d) (hp : p.n ≠ 0) (v : Live p) (w : K) :
    ∃ n, 6 ≤ n ∧ n ≤ 23 ∧ evaluate 0 w (screen d n) ≠ 0 := by
  obtain ⟨n,l,t,g⟩:=obstruction i h hp v (Polynomial.evalRingHom w)
  refine ⟨n,l,t,?_⟩
  simpa only [evaluate,RingHom.comp_apply,Polynomial.coe_evalRingHom,map_zero,
    Polynomial.coeff_zero_eq_eval_zero] using g

#print axioms necessary
#print axioms obstruction

def atColumn (w : K) (f : Biv K) := Polynomial.map (Polynomial.evalRingHom w) f

omit [CharZero K] in
lemma along (f : Biv K) (r w : K) :
    Polynomial.eval r (atColumn w f)=evaluate r w f := by
  rw [atColumn,Polynomial.eval_map,evaluate,RingHom.comp_apply,
      Polynomial.coe_evalRingHom]
  have h:=Polynomial.eval₂_at_apply (p:=f) (Polynomial.evalRingHom w) (Polynomial.C r)
  simpa using h

theorem fixed_height (i : I) (h : Data p d) (hp : p.n ≠ 0) (v : Live p) (w : K) :
    {r : K | Accepts d r w}.Finite := by
  obtain ⟨n,l,t,e⟩:=at_height i h hp v w
  rw [←along] at e
  have m : atColumn w (screen d n)≠0 := fun s=>e (s ▸ Polynomial.eval_zero)
  refine (Polynomial.finite_setOfPred_isRoot m).subset ?_
  intro r a
  change Polynomial.eval r (atColumn w (screen d n))=0
  rw [along]
  exact a n l t

end

end LineBuild
