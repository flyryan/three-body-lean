import JacobiCartesian

/-! A generic point in an ordered field. It has exactly the equations of
the real family and keeps every strict sign shared by all the states. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] 

open Filter

def primeFilter (W : Set State) (p : (Vanish W).IsPrime) : Filter State where
  sets := {s | ∃ a∉Vanish W, ∀ x∈W, observe x a≠0 → x∈s}
  univ_sets := ⟨1,p.one_notMem,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨a,n,h⟩ k
    exact ⟨a,n,fun x i b => k (h x i b)⟩
  inter_sets := by
    rintro s t ⟨a,n,h⟩ ⟨b,m,k⟩
    refine ⟨a*b,p.mul_notMem n m,?_⟩
    intro x i v
    rw [map_mul] at v
    exact ⟨h x i (left_ne_zero_of_mul v),k x i (right_ne_zero_of_mul v)⟩

lemma germ_roots (U : Ultrafilter State) : Roots (Germ (U : Filter State) ℝ) := by
  intro y
  refine Germ.inductionOn y ?_
  intro f k
  have v : ∀ᶠ x in (U : Filter State), 0<f x :=
    (Germ.coe_lt (f:=fun _ => 0) (g:=f)).mp k
  let r := fun x => Real.sqrt (f x)
  refine ⟨(↑r : Germ (U : Filter State) ℝ),?_⟩
  rw [←Germ.coe_mul,Germ.coe_eq]
  exact v.mono fun x h => Real.mul_self_sqrt h.le

theorem generic {W : Set State} (p : (Vanish W).IsPrime) :
    ∃ U : Ultrafilter State, RingHom.ker (germAt U)=Vanish W ∧
      ∀ f, (∀ x∈W, 0<observe x f) → 0<germAt U f := by
  have hn : (primeFilter W p).NeBot := by
    rw [neBot_iff]
    intro e
    have h : ∅∈primeFilter W p := by rw [e];exact mem_bot
    obtain ⟨a,n,t⟩ := h
    exact n (fun x i => Classical.byContradiction (t x i))
  let U := Ultrafilter.of (primeFilter W p)
  have v : ∀ᶠ x in (U : Filter State), x∈W :=
    Ultrafilter.of_le _ (show W∈primeFilter W p from ⟨1,p.one_notMem,fun _ k _ => k⟩)
  refine ⟨U,?_,?_⟩
  · ext f
    rw [RingHom.mem_ker,germ_zero]
    refine ⟨fun k => ?_,fun i => v.mono i⟩
    by_contra n
    have a : ∀ᶠ x in (U : Filter State), observe x f≠0 :=
      Ultrafilter.of_le _ (show {x | observe x f≠0}∈primeFilter W p from
        ⟨f,n,fun _ _ h => h⟩)
    obtain ⟨x,b,c⟩ := (a.and k).exists
    exact b c
  intro f b
  exact (Germ.coe_lt (f:=fun _ => 0) (g:=fun x => observe x f)).mpr (v.mono b)

end
end Three.Jacobi
