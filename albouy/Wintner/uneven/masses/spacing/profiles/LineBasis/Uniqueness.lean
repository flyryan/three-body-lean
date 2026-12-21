module

public import LineBasis.Physical
public import LineCensus.Scaling

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

open Strait Tilt Horizon LinePencil Set Filter
variable {I : Set ℝ} {Q V : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ : ℝ}

lemma steady (b : Balanced m u v l) :
    LineCensus.Steady m (sites u v) l := by
  have r (i : Label) : LineCensus.draw m (sites u v) i=LineGuard.pull u v m i := by
    unfold LineCensus.draw LineGuard.pull
    apply Finset.sum_congr rfl
    intro j _
    simp only [LineCensus.radial,div_eq_mul_inv,←inv_pow]
    ring
  intro i j
  rw [LineCensus.defect,LineCensus.defect,r,r]
  linear_combination b i-b j

lemma unique_shape {u' v' l' : ℝ} (k : ∀ i,0<m i)
    (s : 2<u) (r : u<v) (h : Balanced (LineGuard.mass m) u v l)
    (s' : 2<u') (r' : u'<v') (h' : Balanced (LineGuard.mass m) u' v' l') :
    u=u' ∧ v=v' ∧ l=l' := by
  have q:=LineOpen.increasing s r
  have f:=LineOpen.increasing s' r'
  obtain ⟨c,d,_,h₀⟩:=LineCensus.unique_line (scaled_pos k) q.injective f.injective
    (fun i j=>q.lt_iff_lt.trans f.lt_iff_lt.symm) (steady h) (steady h')
  have e:=h₀ 0
  have a:=h₀ 1
  have x:=h₀ 2
  have y:=h₀ 3
  norm_num [sites] at e a x y
  obtain rfl : d=0:=by linarith
  obtain rfl : c=1:=by linarith
  simp only [one_mul,add_zero] at x y
  subst u' v'
  exact ⟨rfl,rfl,unique_rate h h'⟩

/-- For a fixed ordered mass list the same finite set works for all
scales and origins, with the smaller of the outer gaps placed first. -/
theorem by_mass (k : ∀ i,0<m i) (n : ¬LineCensus.PairedOrder m) :
    ∃ L : Finset Profile,L.card≤8 ∧
      ∀ u v : ℝ,2<u → u<v → 2≤v-u → Tested m u v L := by
  by_cases w : ∃ u v l : ℝ,2<u ∧ u<v ∧ 2≤v-u ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,d,h⟩:=w
    obtain ⟨L,j,f⟩:=physical s r d k n
    refine ⟨L,j,?_⟩
    intro x y s' r' d' I Q V U B ν x₀ y₀ z₀ σ α β γ p δ t hc flat fr e eq
    obtain ⟨rfl,rfl,_⟩:=unique_shape k s r h s' r' (fr.eq hc.inward)
    exact f hc flat fr e eq
  refine ⟨∅,by simp,?_⟩
  intro x y s r d I Q V U B ν x₀ y₀ z₀ σ α β γ p δ t hc flat fr
  exact False.elim (w ⟨x,y,_,s,r,d,fr.eq hc.inward⟩)

end LineBasis
