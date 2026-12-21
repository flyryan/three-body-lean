module

public import LineZero.Transfer

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep Tilt Horizon Set Filter Topology LinePencil
variable {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ p δ : ℝ}


structure Turn (m : Label→ℝ) (I : Set ℝ) (Q V₀ : ℝ→Row Label ℝ) (U B : Row Label ℝ)
    : Prop extends Separate m I Q V₀ U where
  out : Gives m Q U B
  latePlane : ∀ᶠ t in atTop,leanOn (Q t)
  moving : ¬Plane I Q
  shear : Slope U B 0

lemma prepare (a : Turn m I Q V₀ U B)
    (n : ¬LineCensus.PairedOrder m) (o : InOrder U u v) (h : 2<u) (d : u<v) :
    ∃ ν x y z σ α γ, Central m I Q V₀ U B ν ∧ Oblique U B x y z σ α 0 γ u v := by
  obtain ⟨_,x,y,z,α,γ,e⟩:=a.shear
  have b:=move_frame e
  obtain ⟨_,_,_,e₀,r⟩:=LineNormal.forward a.away o h d b
  obtain ⟨ν,hc⟩:=LineNormal.toward a.toSeparate a.out a.latePlane a.moving n e₀ r
  have t:=o.frame a.away b.line b.orthogonal.en
  generalize (axis U 0 x 1 / 2)=r₀ at t
  obtain ⟨i,j,w⟩:=Firth.section_area a.toSeparate a.out a.moving b.line b.orthogonal 0
  refine ⟨ν,x,y,z,_,α,γ,hc,b,t,le_rfl,?_⟩
  rintro ⟨k,hk⟩
  apply w
  simp only [area,b.along,Pi.smul_apply,smul_eq_mul,t.coord,hk]
  ring

lemma Turn.shape (a : Turn m I Q V₀ U B) (n : ¬LineCensus.PairedOrder m)
    (o : InOrder U u v) (h : 2<u) (d : u<v) :
    ∃ l,Balanced (LineGuard.mass m) u v l := by
  obtain ⟨_,_,_,_,_,_,_,t,r⟩:=prepare a n o h d
  exact ⟨_,r.eq t.inward⟩

theorem short (k : ∀ i,0<m i) (n : ¬LineCensus.PairedOrder m) :
    ∃ L : Finset Picture,L.card≤3 ∧ ∀ {u v I Q V₀ U B},
      Turn m I Q V₀ U B → InOrder U u v → 2<u → u<v → 2≤v-u → Covers L U B := by
  by_cases w : ∃ u v l : ℝ,2<u ∧ u<v ∧ 2≤v-u ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,d,e⟩:=w
    obtain ⟨R,c,f⟩:=three s r d (LineBasis.scaled_pos k) (LineBasis.no_pair (k 0) n) e
    let φ:=template (LineGuard.mass m) u v
    refine ⟨R.image φ,Finset.card_image_le.trans c,?_⟩
    intro i j I Q V₀ U B a o h g _
    obtain ⟨_,_,_,_,_,_,_,t,z⟩:=prepare a n o h g
    obtain ⟨rfl,rfl,rfl⟩:=LineBasis.unique_shape k s r e h g (z.eq t.inward)
    obtain ⟨p,δ,y₃,_,j⟩:=z.pose
    have eq:=(j 1 one_ne_zero).eqn
    simp only [inv_one,one_mul] at eq
    have b:=LineBasis.portrait_family t a.latePlane z eq
    exact ⟨_,Finset.mem_image_of_mem φ (f _ _ _ _ _ b),fits s r d n t a.latePlane z eq⟩
  refine ⟨∅,by simp,?_⟩
  intro u v I Q V₀ U B a o h d z
  obtain ⟨l,q⟩:=a.shape n o h d
  exact (w ⟨_,_,l,h,d,z,q⟩).elim

end LineZero
