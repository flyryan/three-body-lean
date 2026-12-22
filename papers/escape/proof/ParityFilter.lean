import HorizonFinal

/-! Eight times the part changing sign with one specified distance. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j l : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}


structure Commuting (σ : Fin 3 → K →+* K) : Prop where
  twice : ∀ i x, σ i (σ i x)=x
  swap : ∀ i j x, σ i (σ j x)=σ j (σ i x)

def fixed (σ : Fin 3 → K →+* K) (x : K) : Prop := ∀ i, σ i x=x
def signed (σ : Fin 3 → K →+* K) (i : Fin 3) (x : K) : Prop :=
  ∀ j, σ j x=if j=i then -x else x

def sieve (σ : Fin 3 → K →+* K) (i j : Fin 3) (x : K) : K :=
  if j=i then x-σ j x else x+σ j x

def part (σ : Fin 3 → K →+* K) (i : Fin 3) (x : K) :=
  sieve σ i 2 (sieve σ i 1 (sieve σ i 0 x))

lemma sieve_add (σ : Fin 3 → K →+* K) (i j : Fin 3) (x y : K) :
    sieve σ i j (x+y)=sieve σ i j x+sieve σ i j y := by
  unfold sieve
  rw [map_add]
  split <;> ring

lemma plus (σ : Fin 3 → K →+* K) (i : Fin 3) (x y : K) :
    part σ i (x+y)=part σ i x+part σ i y := by simp only [part,sieve_add]

lemma sieve_times (i j : Fin 3) (y : K) (h : fixed σ x) :
    sieve σ i j (x*y)=x*sieve σ i j y := by
  unfold sieve
  rw [map_mul,h]
  split <;> ring

lemma times (i : Fin 3) (y : K) (h : fixed σ x) : part σ i (x*y)=x*part σ i y := by
  simp only [part,sieve_times _ _ _ h]

lemma kept (h : ∀ i, ∀ x∈T, σ i x∈T) (m : x∈T) (i : Fin 3) : part σ i x∈T := by
  have l (j) (y : K) (n : y∈T) : sieve σ i j y∈T := by
    unfold sieve
    split
    · exact T.sub_mem n (h _ _ n)
    · exact T.add_mem n (h _ _ n)
  exact l 2 _ (l 1 _ (l 0 _ m))

end
end Three.Parity
