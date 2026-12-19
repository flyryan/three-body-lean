import EnergySigns

/-! Restrict to the physical energy level. There, contraction to
Cartesian polynomials recovers the regular zero locus point for point. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable {m : Data} {h : ℝ} {I : Ideal Phase} {r : Snapshot} {S : Set Snapshot}

lemma regular_root (r : Snapshot) (e) : observe (relative r) (rootVar e)≠0 :=
  ((root_unit e).map _).ne_zero

theorem energy_lift (a : m.H-sc h∈I) (ok : m.Valid r) (k : m.energy r.1 r.2=h)
    (ev : ∀ f∈I.comap cartIn, eval (cartVars r) f=0) :
    I≤RingHom.ker (observe (relative r)) := by
  let p := RingHom.ker (eval (cartVars r))
  let ω := observe (relative r)
  have eq (f) : ω (cartIn f)=eval (cartVars r) f := DFunLike.congr_fun (read_cart ok) f
  have n (e) : (sumAlgEquiv ℝ Idx Idx).symm (C (RealPhase.square e))∉p := by
    rw [show p=RingHom.ker (eval (cartVars r)) from rfl,RingHom.mem_ker,←eq,cart_square,map_pow]
    exact pow_ne_zero _ (regular_root r e)
  obtain ⟨P,b,d,g⟩ := lift_regular (I:=I) (p:=p) (RingHom.ker_isPrime _)
    (fun f l => ev f l) n
  let ψ := Ideal.Quotient.mk P
  let η := ψ.comp sc
  have same (f) : ψ (cartIn f)=η (ω (cartIn f)) := by
    change ψ (cartIn f)=ψ (sc (ω (cartIn f)))
    rw [eq,←cart_c,←sub_eq_zero,←map_sub,←map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change _∈P.comap cartIn
    rw [g]
    show eval (cartVars r) _=0
    rw [map_sub,eval_C,sub_self]
  have j : ψ m.H=η (ω m.H) := by
    have e : ω m.H=h := (read_energy ok).trans k
    rw [e]
    have w : ψ (m.H-sc h)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (d a)
    rw [map_sub,sub_eq_zero] at w
    exact w
  have e := energy_selects (ψ:=ψ) (η:=η) ok same j
  intro x hx
  have z : ψ x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (d hx)
  rw [e,RingHom.comp_apply,map_eq_zero_iff _ η.injective] at z
  exact z

def ordinaryZeros (S : Set Snapshot) (r : Snapshot) :=
  ∀ f∈cartEquations S, eval (cartVars r) f=0

theorem ordinary_iff (a : ∀ t∈S, m.Valid t) (e : ∀ t∈S, m.energy t.1 t.2=h)
    (ok : m.Valid r) (k : m.energy r.1 r.2=h) :
    ordinaryZeros S r ↔ relative r∈Zeros (equationsOf S) := by
  rw [ordinaryZeros,cart_comap a]
  constructor
  · intro l
    have u := energy_lift ((fixed_H a).mpr e) ok k l
    exact ⟨r.1.admissible.mpr ok.1,fun _ h => u h⟩
  · intro z f w
    rw [←read_cart ok]
    exact z.2 _ w

theorem cartesian_exact (a : ∀ t∈S, m.Valid t) (e : ∀ t∈S, m.energy t.1 t.2=h)
    (alg : Zeros (equationsOf S)=relative '' S) (ok : m.Valid r) :
    r∈S ↔ m.energy r.1 r.2=h ∧ ordinaryZeros S r := by
  refine ⟨fun hr => ⟨e r hr,fun _ v => v r hr⟩,?_⟩
  rintro ⟨k,l⟩
  have z := (ordinary_iff a e ok k).mp l
  rw [alg] at z
  obtain ⟨t,u,w⟩ := z
  have f := congrArg m.restore w
  rw [m.restore_rel (a t u),m.restore_rel ok] at f
  exact f ▸ u

#print axioms energy_lift
#print axioms ordinary_iff
#print axioms cartesian_exact
end
end Three.RealPhase.Data
