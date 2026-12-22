import RadialOrderFinal

/-! The sign action extends from the position field to the independent slope chart. -/
namespace Three.Transfer
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity SquareClasses
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {σ : Fin 3 → K →+* K} {g y b a n u : E} {w e : K} {i j : Fin 3}
    (h : P.PlanarChart ι.range φ q) (A : Action φ q.stream q.t (P.map (φ.comp C)).ρ)
include h A


omit A [CharZero E] in
lemma inclusion :
    h.model.cart≤(track q.law).ratios.comap (φ.comp C) := by
  obtain ⟨x,r,y,d⟩ := h.ray.positions
  exact h.model.least ⟨fun a b => (track q.law).fixed_ratio
    (x:=φ (C a)) (q.still (h.base a b)),x,r,y,d,comap_field (field_ratios _) _⟩

omit [CharZero E] in
lemma roots : Branch.Roots (track q.law).ratios (P.map (φ.comp C)).ρ A.σ := by
  refine ⟨?_,(h.model.good.map (φ.comp C)).nr,A.fix,?_,?_⟩
  · intro i
    have u := inclusion h (h.model.mem_q i)
    change (φ.comp C) (P.ρ i*P.ρ i)∈(track q.law).ratios at u
    rw [map_mul] at u
    exact u
  · intro i;rw [A.reverse,ite_eq_left rfl]
  · intro i j t;rw [A.reverse,ite_eq_right t]

lemma symmetry : Commuting A.σ :=
  Parity.commute (roots h A) h.gen (field_ratios _)
    (h.ray.cuts (h.model.good.map _) h.clear).seven

variable (s : Branch.Roots h.model.cart P.ρ σ)
include s

omit [CharZero E] in
lemma agrees (i : Fin 3) (x : K) :
    (φ.comp C) (σ i x)=A.σ i ((φ.comp C) x) := by
  let j := φ.comp C
  let L := (j.comp (σ i)).eqLocus ((A.σ i).comp j)
  have u : h.model.cart≤L := by
    intro v m
    change j (σ i v)=A.σ i (j v)
    rw [s.fix i _ m,A.fix i _ (inclusion h m)]
  have r (l : Fin 3) : P.ρ l∈L := by
    change j (σ i (P.ρ l))=A.σ i ((P.map j).ρ l)
    rw [A.reverse]
    by_cases n : i=l
    · subst l;rw [s.neg,map_neg,ite_eq_left rfl];rfl
    · rw [s.other i l n,ite_eq_right n];rfl
  have f : tower h.model.indep≤L := tower_le h.model.indep u (r 0) (r 1) (r 2)
  exact f ((h.model.generated h.model.inside).span h.model.inside.field h.model.indep x)

end
end Three.Transfer
