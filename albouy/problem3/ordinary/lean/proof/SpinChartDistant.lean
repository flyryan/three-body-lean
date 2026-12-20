import SpinChartOrdinary

/-! The divisor at infinity in the chart reciprocal to the first position coordinate. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


def reciprocal (P : Body K) (q : K) (i : Fin 4) := if i=0 then q else q*P.cols i

variable (h : Lift (RingHom.id K) 1 1 G D δ) (f : Newton P B w D)
    (r : Weights P B (RingHom.id K) T q 1 1 1 c₀)
include h f r

lemma distant_rate (i : Fin 4) :
    pos G q*δ (pos G (P.cols i))∈target G T := by
  obtain ⟨x,k,l⟩ := r.rate h f i
  rw [map_one,one_mul] at l
  exact (show pos G q*δ (pos G (P.cols i))=x from l).symm ▸ k

lemma distant_parameter (j : q*P.x=1) :
    Multiple (target G T) (pos G q) (δ (pos G q)) := by
  have e : pos G q*pos G P.x=1 := by rw [←map_mul,j,map_one]
  have v := prodD h.law (pos G q) (pos G P.x)
  rw [e,h.law.one] at v
  refine ⟨_,(target G T).neg_mem (distant_rate h f r 0),?_⟩
  change δ (pos G q)=pos G q* -(pos G q*δ (pos G P.x))
  linear_combination -pos G q*v-δ (pos G q)*e

lemma distant_gen (j : q*P.x=1) (i : Fin 4) :
    reciprocal P q i∈tested (RingHom.id K) G T 1 h.law := by
  obtain ⟨x,k,l⟩ := distant_parameter h f r j
  unfold reciprocal
  split
  · refine ⟨old G r.sc,_,(target G T).mul_mem (old G r.sc) k,?_⟩
    change δ (pos G q)=pos G 1*_
    rw [map_one,one_mul,l]
  · refine ⟨old G (r.col i),_,(target G T).add_mem
      ((target G T).mul_mem k (old G (r.col i))) (distant_rate h f r i),?_⟩
    change δ (pos G (q*P.cols i))=pos G 1*(x*pos G (q*P.cols i)+_)
    rw [map_one,one_mul,map_mul,prodD h.law,l]
    ring

end
end Three.Charted
