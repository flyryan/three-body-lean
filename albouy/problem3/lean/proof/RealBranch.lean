import Parametric

/-! An actual real branch can be selected from an arbitrary family of
regular states realizing independent parameters. The kernel of this
selection is exactly the vanishing ideal of its regular real locus. -/
namespace Three.RealPhase
noncomputable section
open Filter
variable {C : Type} [CommRing C] [IsDomain C]

def realizes (f : C →+* Phase) (W : Set State) :=
  ∀ a, a ≠ 0 → ∃ x ∈ W, observe x (f a) ≠ 0

structure GenericOn (f : C →+* Phase) (W : Set State)
    {F : Type} [Field F] (φ : Phase →+* F) : Prop where
  free : Function.Injective (φ.comp f)
  compatible : Vanish (Zeros (RingHom.ker φ))=RingHom.ker φ
  zero (p) : (∀ x∈W, observe x p=0) → φ p=0
  nonzero (p) : (∀ x∈W, observe x p≠0) → φ p≠0

def localFilter (f : C →+* Phase) (W : Set State) : Filter State where
  sets := {s | ∃ a, a≠0 ∧ ∀ x∈W, observe x (f a)≠0 → x∈s}
  univ_sets := ⟨1,one_ne_zero,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨a,n,h⟩ l
    exact ⟨a,n,fun x hx v => l (h x hx v)⟩
  inter_sets := by
    rintro s t ⟨a,n,h⟩ ⟨b,m,k⟩
    refine ⟨a*b,mul_ne_zero n m,?_⟩
    intro x hx v
    rw [map_mul,map_mul] at v
    exact ⟨h x hx (left_ne_zero_of_mul v),k x hx (right_ne_zero_of_mul v)⟩

def germAt (U : Ultrafilter State) : Phase →+* Germ (U : Filter State) ℝ where
  toFun p := ↑(fun x => observe x p)
  map_add' _ _ := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_add _ _ _)
  map_mul' _ _ := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_mul _ _ _)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_one _)
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => map_zero _)

lemma germ_zero (U : Ultrafilter State) (p) :
    germAt U p=0 ↔ ∀ᶠ x in (U : Filter State), observe x p=0 := Germ.coe_eq

lemma germ_compatible (U : Ultrafilter State) (h : ∀ᶠ x in (U : Filter State), regular x) :
    Vanish (Zeros (RingHom.ker (germAt U)))=RingHom.ker (germAt U) := by
  let P := RingHom.ker (germAt U)
  let := phase_noetherian
  obtain ⟨n,f,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  have u : Ideal.span (Set.range f)=P := gen
  have e : ∀ᶠ x in (U : Filter State), ∀ i, observe x (f i)=0 := by
    apply eventually_all.mpr
    intro i
    apply (germ_zero U _).mp
    change f i∈P
    rw [←u]
    exact Ideal.subset_span (Set.mem_range_self i)
  refine le_antisymm ?_ (fun p hp x hx => hx.2 p hp)
  intro p hp
  apply (germ_zero U p).mpr
  filter_upwards [h,e] with x a z
  have sub : P≤RingHom.ker (observe x) := by
    rw [←u,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact z i
  exact hp x ⟨a,fun _ k => sub k⟩

theorem genericOn {f : C →+* Phase} {W : Set State} (h : realizes f W)
    (a : ∀ x∈W, regular x) :
    ∃ (F : Type) (_ : Field F) (φ : Phase →+* F), GenericOn f W φ := by
  have hn : (localFilter f W).NeBot := by
    rw [neBot_iff]
    intro e
    have he : ∅∈localFilter f W := by rw [e];exact mem_bot
    obtain ⟨b,n,p⟩ := he
    obtain ⟨x,hx,k⟩ := h b n
    exact p x hx k
  let V := Ultrafilter.of (localFilter f W)
  have ev : ∀ᶠ x in (V : Filter State), x∈W :=
    Ultrafilter.of_le _ (show W∈localFilter f W from ⟨1,one_ne_zero,fun _ k _ => k⟩)
  refine ⟨_,inferInstance,germAt V,?_,germ_compatible V (ev.mono a),?_,?_⟩
  · intro b c e
    apply sub_eq_zero.mp
    by_contra n
    have k : ∀ᶠ x in (V : Filter State), observe x (f (b-c))≠0 :=
      Ultrafilter.of_le _ (show {x | observe x (f (b-c))≠0}∈localFilter f W from
        ⟨b-c,n,fun _ _ v => v⟩)
    have z : germAt V (f (b-c))=0 := by
      rw [map_sub,map_sub,sub_eq_zero]
      exact e
    obtain ⟨x,d,r⟩ := (k.and ((germ_zero V _).mp z)).exists
    exact d r
  · exact fun p g => (germ_zero V _).mpr (ev.mono g)
  · intro p g e
    obtain ⟨x,d,r⟩ := (ev.and ((germ_zero V _).mp e)).exists
    exact g x d r

#print axioms genericOn
end
end Three.RealPhase
