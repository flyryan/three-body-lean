import SpinChartAcceleration

/-! Regular data away from a collision and at infinity. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


structure Geometry (P : Body K) (B R : Subring K) : Prop where
  base : B≤R
  cols : ∀ i, P.cols i∈R
  generate : Source B P.cols R

lemma Geometry.position (m : Geometry P B R) (k : ∀ x∈R, ι x∈S) :
    Position P B ι S 1 :=
  ⟨S.one_mem,one_ne_zero,fun _ l => k _ (m.base l),fun i => by rw [one_mul];exact k _ (m.cols i)⟩

lemma Geometry.weights (m : Geometry P B R) (u : UnitsAt R P.ρ)
    (a : Branch.Parameter (cover R P.ρ) q) (M : P.Constants B) :
    Weights P B (RingHom.id K) (cover R P.ρ) 1 1 q q q := by
  have h := m.position (ι:=RingHom.id K) (S:=cover R P.ρ)
    (fun _ l => Branch.base _ _ l)
  refine h.weights M one_ne_zero (Subring.one_mem _) a.mem (by ring) (by ring)
    ?_ a.mem (by ring)
  intro i
  simpa only [invR,RingHom.id_apply,one_pow,one_mul,one_div] using u.inv_root i

def farRoots (P : Body K) (q : K) (i : Fin 3) := q*P.ρ i

structure Far (P : Body K) (B R : Subring K) (q : K) : Prop where
  base : B≤R
  recover : q*P.x=1
  coord : ∀ i, reciprocal P q i∈R
  generate : Source B (reciprocal P q) R

lemma Far.weights (m : Far P B R q) (u : UnitsAt R (farRoots P q))
    (a : Branch.Parameter (cover R (farRoots P q)) q) (M : P.Constants B) :
    Weights P B (RingHom.id K) (cover R (farRoots P q)) q 1 1 1 P.x := by
  have h : Position P B (RingHom.id K) (cover R (farRoots P q)) q := by
    refine ⟨a.mem,a.ne,fun _ b => Branch.base _ _ (m.base b),?_⟩
    intro i
    rw [RingHom.id_apply]
    by_cases e : i=0
    · subst i
      change q*P.x∈_
      rw [m.recover]
      exact Subring.one_mem _
    · exact Branch.base _ _ (by simpa only [reciprocal,ite_eq_right e] using m.coord i)
  refine h.weights M one_ne_zero (Subring.one_mem _) (Subring.one_mem _)
    (by ring) m.recover.symm ?_ a.mem ?_
  · intro i
    simpa only [invR,RingHom.id_apply,one_pow,one_div,farRoots] using u.inv_root i
  · linear_combination q*m.recover

end
end Three.Charted
