import ApsisCircleGerms

/-! An element not equal to a real scalar can be specialized without retaining its velocity. -/
namespace Three.ApsisCircle
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Filter Polynomial
variable {E : Type} [Field E] {c : ℝ →+* E} {x : E} {U : Ultrafilter State}


lemma no_equation {u : K U} (a : ∀ r, u ≠ embed U r)
    {p : Polynomial ℝ} (h : eval₂ (embed U) u p=0) : p=0 := by
  classical
  by_contra z
  revert a h
  refine Germ.inductionOn u ?_
  intro f g t
  rw [value_eq] at t
  have k : ∀ᶠ i in (U : Filter State), p.eval (f i)=0 :=
    (Germ.coe_eq (g:=fun _ => (0:ℝ))).mp t
  have l : ∀ᶠ i in (U : Filter State), f i∈p.roots.toFinset :=
    k.mono fun i v => Multiset.mem_toFinset.mpr ((mem_roots z).mpr v)
  obtain ⟨r,e⟩ := eventual_value f _ l
  exact g r ((Germ.coe_eq.mpr e).trans (scalar_eq _).symm)

theorem send {u : K U} (a : ∀ r, u≠embed U r) (v : K U) :
    ∃ l : Place.Link (embed U) (embed U), l.rel u v := by
  let f := eval₂RingHom (embed U) u
  let g := eval₂RingHom (embed U) v
  have h : RingHom.ker f≤RingHom.ker g := by
    intro p b
    have k : p=0 := no_equation a b
    rw [k];exact (RingHom.ker g).zero_mem
  have j (r) : Oval.Share f g (embed U r) (embed U r) := by
    have s := Oval.Share.common f g (C r)
    change Oval.Share f g (eval₂ (embed U) u (C r)) (eval₂ (embed U) v (C r)) at s
    rwa [eval₂_C,eval₂_C] at s
  refine ⟨Place.Link.ofShare h j,?_⟩
  have e := Oval.Share.common f g X
  change Oval.Share f g (eval₂ (embed U) u X) (eval₂ (embed U) v X) at e
  rwa [eval₂_X,eval₂_X] at e

end
end Three.ApsisCircle
