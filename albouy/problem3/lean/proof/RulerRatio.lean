import RulerFamily

/-! On a rotating line the ratio of the two directed gaps is also the ratio of their relative accelerations. Clearing a positive denominator gives the same statement at each real member. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


section
variable {q u v : Idx → E} {t : E}

def relation {A : Type} [CommRing A] (q u : Idx → A) :=
  (x q ⋆₃ x q) • y u-(x q ⋆₃ y q) • x u

def ratio (q : Idx → E) := (x q ⋆₃ y q)/(x q ⋆₃ x q)

lemma clear (a : y q=t • x q) (b : y u=t • x u) : relation q u=0 := by
  rw [relation,a,b,dot_mul,smul_smul,mul_comm,sub_self]

lemma rel_iff (n : x q ⋆₃ x q≠0) :
    relation q u=0 ↔ y u=ratio q • x u := by
  rw [relation,sub_eq_zero]
  constructor
  · intro e
    rw [ratio,div_eq_inv_mul,←smul_smul,←e,inv_smul_smul₀ n]
  intro v
  rw [v,ratio,smul_smul,mul_div_cancel₀ _ n]

lemma map_rel {A F : Type} [CommRing A] [CommRing F]
    (f : A →+* F) (a b) : f ∘ relation a b=relation (f ∘ a) (f ∘ b) := by
  rw [relation,map_subv,smap,smap,map_dot,map_dot]
  rfl

lemma carry (a : x q≠0) (d : Law D) (g : D ∘ q=u) (h : D ∘ u=v)
    (p : y q=t • x q) (b : y u=t • x u) : y v=t • x v := by
  have e : D ∘ y q=y u := congrArg y g
  rw [p,dif_smul d,show D ∘ x q=x u from congrArg x g,b,add_eq_right] at e
  have j := (smul_eq_zero.mp e).resolve_right a
  rw [←h]
  change D ∘ y u=t • (D ∘ x u)
  rw [b,dif_const_smul d j]
end

lemma At.transfer (w : At m h ℓ S φ) (i : r∈S) {f : Idx → Phase}
    (e : relation (φ ∘ position) (φ ∘ f)=0) :
    y (observe (relative r) ∘ f)=ratio r.1.pair • x (observe (relative r) ∘ f) := by
  apply (rel_iff (norm_positive (x_ne (w.valid r i))).ne').mp
  rw [←read_q (w.valid r i),←map_rel]
  rw [←map_rel] at e
  funext j
  exact (w.vanishes _).mp (congrFun e j) _ (Set.mem_image_of_mem relative i)

end
end Three.Ruler
