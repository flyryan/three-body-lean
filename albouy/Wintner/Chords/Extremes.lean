module

public import Chords.Triangle
public import Chords.Fan

/-! Start with a supporting edge whose endpoint masses have maximum sum. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable {X Y : V F} (S : SystemOn D q m)
include S

theorem wedge_exists (g : Chart D q X Y x y) : ∃ a b c u v,Wedge D q a b c u v := by
  classical
  have h := S.run.apart
  have n := S.count
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,t,f⟩ := strict_min (x:=x) (y:=y) fun i j h1 h2 => by
    by_contra z
    exact sub_ne_zero.mpr (h i j z) (by
      rw [g.repr i j,h1,h2,sub_self,sub_self,zero_smul,zero_smul,add_zero])
  let T := univ.erase b
  obtain ⟨i,u⟩ := exists_ne b
  have mem (i) (k : i≠b) : i∈T := mem_erase.mpr ⟨k,mem_univ _⟩
  obtain ⟨a,h1,r⟩ := exists_max_image T (ray x y b t) ⟨i,mem i u⟩
  obtain ⟨c,h2,s⟩ := exists_min_image T (ray x y b t) ⟨i,mem i u⟩
  have ab := (mem_erase.mp h1).1
  have cb := (mem_erase.mp h2).1
  have e (j) : 0≤det x y b a j := by
    by_cases k : j=b
    · simp [det,k]
    exact (rays f ab k).mpr (r _ (mem _ k))
  have l (j) : 0≤det x y b j c := by
    by_cases k : j=b
    · simp [det,k]
    exact (rays f k cb).mpr (s _ (mem _ k))
  refine ⟨a,b,c,formed g ((e c).lt_of_ne ?_) e l⟩
  intro q0
  have ac := (rays f cb ab).mp (by unfold det at q0 ⊢; linarith)
  obtain ⟨z,o⟩ := S.leans.wide.third (h a b ab)
  have zb : z≠b := by intro w;apply o;rw [w,sub_self,map_zero]
  have u := (rays f zb ab).mpr (ac.trans (s z (mem _ zb)))
  have v := e z
  have f0 : det x y b a z=0 := by unfold det at u v ⊢; linarith
  apply o;rw [area g,f0,zero_smul]

def MaximalEdge (D : Derivation ℤ F F) (q : Row ι F) (m : ι→F) (a b : ι) :=
  ∀ i j k u v, Wedge D q i j k u v → m i + m j ≤ m a + m b

theorem heaviest (g : Chart D q X Y x y) :
    ∃ a b c d e z w t,Fan D q a b c d e z w t ∧ MaximalEdge D q m a b := by
  classical
  obtain ⟨a,b,c,u,v,k⟩ := wedge_exists S g
  let T := (univ:Finset (ι×ι)).filter fun h => ∃ i z w,Wedge D q h.1 h.2 i z w
  have h : (a,b)∈T := mem_filter.mpr ⟨mem_univ _,c,u,v,k⟩
  obtain ⟨⟨i,j⟩,m0,top⟩ := exists_max_image T (fun h => m h.1+m h.2) ⟨_,h⟩
  obtain ⟨l,z,w,p⟩ := (mem_filter.mp m0).2
  obtain ⟨d,e,t,g⟩ := p.fan S
  exact ⟨i,j,l,d,e,z,w,t,g,fun a b c x y k =>
    top (a,b) (mem_filter.mpr ⟨mem_univ _,c,x,y,k⟩)⟩

end Chords
