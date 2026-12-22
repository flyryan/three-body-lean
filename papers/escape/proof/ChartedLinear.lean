import ChartedRepresent

/-! Read the linear part of an affine cofactor by evaluation at three points. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}


lemma eval_regular {q : UV L} (m : q∈charts S) (j : x∈S) (k : y∈S) :
    atPair (RingHom.id L) x y q∈S := by
  let g := atPair (RingHom.id L) x y
  have h : charts S≤S.comap g := by
    apply chart_contains
    · intro a l
      change atPair (RingHom.id L) x y (c a)∈S
      rw [at_c];exact l
    · intro i
      fin_cases i
      · change atPair (RingHom.id L) x y U∈S
        rw [at_u];exact j
      · change atPair (RingHom.id L) x y UV.V∈S
        rw [at_v];exact k
  exact h m

lemma at_linear (P : Body K) (u e : K) (ι : K →+* L) (b d x y : L) :
    atPair (RingHom.id L) x y (c d*subUV ι b (c u+c e*P.wedge))=
    d*ι u+d*b⁻¹*ι e*(ι P.r*x-ι P.x*y) := by
  simp only [wedge,map_mul,map_add,map_sub,sub_u,sub_v,sub_c,
    at_c,at_u,at_v,RingHom.id_apply]
  ring

lemma linear (j : c d*subUV ι b (c u+c e*P.wedge)∈charts S) :
    d*b⁻¹*ι e*ι P.r∈S ∧ d*b⁻¹*ι e*ι P.x∈S := by
  have z := eval_regular j S.zero_mem S.zero_mem
  have k := eval_regular j S.one_mem S.zero_mem
  have l := eval_regular j S.zero_mem S.one_mem
  rw [at_linear] at z k l
  exact ⟨by convert S.sub_mem k z using 1;ring,by convert S.sub_mem z l using 1;ring⟩

end
end Three.Charted
