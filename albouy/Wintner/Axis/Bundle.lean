module

public import Axis.Select

/-! Combining opposite projections before the pole test. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}

structure Bundle (D : Derivation ℤ F F) (S : Finset ι) (x d w : ι→F) : Prop where
  fixed : ∀ i∈S, w i∈still D
  nz : ∀ i∈S, w i≠0
  roots : ∀ i∈S, (d i)^2=1+(x i)^2
  positive : ∀ i∈S, 0<d i
  unique : Set.InjOn x S
  size : S.card≤6
  few : Few D S d
  rank : RankTwo D S x
  f : ∑ i∈S, lineWeight w d x i=0
  g : ∑ i∈S, lineWeight w d (fun i => D (x i)) i=0

def collected (S : Finset ι) (x w : ι → F) (i : ι) :=
  ∑ j∈S with (x j)^2=(x i)^2, if x j=x i then w j else -w j

namespace Bundle
variable (u : Bundle D S x d w)
include u

omit [IsStrictOrderedRing F] in
theorem const (i : ι) : collected S x w i ∈ still D := by
  apply sum_mem
  intro j hj
  have a := u.fixed _ (mem_filter.mp hj).1
  split
  · exact a
  exact (still D).neg_mem a

theorem same_d (p : i∈S) (q : j∈S) (e : (x i)^2=(x j)^2) : d i=d j := by
  apply (pow_left_strictMonoOn₀ (n:=2) (by decide)).injOn (u.positive i p).le (u.positive j q).le
  dsimp only
  rw [u.roots i p,u.roots j q,e]

theorem collect {T : Finset ι} (sub : T⊆S) (inj : Set.InjOn (fun i => (x i)^2) T)
    (full : T.image (fun i => x i^2) = S.image (fun i => x i^2))
    {f : ι→F} (sign : ∀ i j, x i=x j → f i=f j)
    (minus : ∀ i j, x i= -x j → f i= -f j) :
    ∑ k∈T, lineWeight (collected S x w) d f k = ∑ k∈S,lineWeight w d f k := by
  have B := sum_fiberwise_of_maps_to (s:=S) (t:=T.image (fun i => x i^2))
    (g:=fun i => x i^2) (fun i hi => full.symm ▸ mem_image_of_mem _ hi) (lineWeight w d f)
  rw [sum_image inj] at B
  refine (sum_congr rfl ?_).trans B
  intro k hk
  unfold lineWeight collected
  rw [sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  obtain ⟨p,q⟩ := mem_filter.mp hj
  rw [u.same_d p (sub hk) q,←div_eq_mul_inv]
  split
  next e => rw [sign j k e]
  next e =>
    rw [minus j k ((sq_eq_sq_iff_eq_or_eq_neg.mp q).resolve_left e)]
    ring

theorem drop_zero {T : Finset ι} (sub : T⊆S) (inj : Set.InjOn (fun i => (x i)^2) T)
    (full : T.image (fun i => x i^2) = S.image (fun i => x i^2))
    {f : ι→F} (sign : ∀ i j, x i=x j → f i=f j)
    (minus : ∀ i j, x i= -x j → f i= -f j) :
    ∑ k∈T with collected S x w k≠0, lineWeight (collected S x w) d f k = ∑ k∈S,lineWeight w d f k := by
  refine (sum_subset (filter_subset _ _) ?_).trans (u.collect sub inj full sign minus)
  intro k hk b
  have z := not_not.mp (fun q => b (mem_filter.mpr ⟨hk,q⟩))
  rw [lineWeight,z,zero_mul,zero_div]
end Bundle
end Axis
