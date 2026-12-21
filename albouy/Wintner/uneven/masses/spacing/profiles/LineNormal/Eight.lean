module

public import LineNormal.Read

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


structure Turn (m : Label→ℝ) (I : Set ℝ) (Q V₀ : ℝ→Row Label ℝ) (U B : Row Label ℝ)
    : Prop extends Separate m I Q V₀ U where
  out : Gives m Q U B
  latePlane : ∀ᶠ t in atTop,leanOn (Q t)
  moving : ¬Plane I Q
  shear : ∃ β, Slope U B β ∧ β≠0

abbrev PathPair := (ℝ→Row Label ℝ) × (ℝ→Row Label ℝ)

def target (m : Label→ℝ) (U B : Row Label ℝ) : PathPair :=
  if h : ∃ w : PathPair, Model m U B w.1 w.2 then h.choose else 0

lemma identifies (a : Turn m I Q V₀ U B) {U' B' : Row Label ℝ}
    (S : Shift) (hu : S.vel U=U') (hb : S.intercept m U B=B') :
    Matches Q V₀ (target m U' B').1 (target m U' B').2 := by
  subst U' B'
  have h : ∃ w : PathPair, Model m (S.vel U) (S.intercept m U B) w.1 w.2 :=
    ⟨(S.posAt Q, S.velAt V₀), S.data a.out, S.final a.toSeparate a.out⟩
  rw [target,dite_eq_left h]
  exact unique_tail a.toSeparate a.out S rfl rfl h.choose_spec

lemma Turn.shape (a : Turn m I Q V₀ U B) (n : ¬LineCensus.PairedOrder m)
    (o : InOrder U u v) (h : 2<u) (d : u<v) :
    ∃ l,Balanced (LineGuard.mass m) u v l := by
  obtain ⟨_,b,z⟩:=a.shear
  obtain ⟨_,_,_,_,_,_,_,_,t,r⟩:=prepare a.toSeparate a.out a.latePlane a.moving n o h d b z
  exact ⟨_,r.eq t.inward⟩

def Covers (L : Finset PathPair) (Q V₀ : ℝ→Row Label ℝ) :=
  ∃ w ∈ L, Matches Q V₀ w.1 w.2

theorem ordered (k : ∀ i,0<m i) (n : ¬LineCensus.PairedOrder m) :
    ∃ L : Finset PathPair,L.card≤8 ∧ ∀ {u v I Q V₀ U B},
      Turn m I Q V₀ U B → InOrder U u v → 2<u → u<v → 2≤v-u → Covers L Q V₀ := by
  by_cases w : ∃ u v l : ℝ,2<u ∧ u<v ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,e⟩:=w
    obtain ⟨R,c,f⟩:=LineBasis.by_mass k n
    let φ (P : LineBasis.Profile):=target m (standard u v) (record m u v P)
    refine ⟨R.image φ,Finset.card_image_le.trans c,?_⟩
    intro i j I Q V₀ U B a o h d gap
    obtain ⟨_,b,z⟩:=a.shear
    obtain ⟨_,ν,x,y,z₀,σ,α,γ,t,g⟩:=prepare a.toSeparate a.out a.latePlane a.moving n o h d b z
    obtain ⟨rfl,rfl,_⟩:=LineBasis.unique_shape k s r e h d (g.eq t.inward)
    obtain ⟨p,δ,y₃,_,j⟩:=g.pose
    have eq:= (j 1 one_ne_zero).eqn
    simp only [inv_one,one_mul] at eq
    obtain ⟨ne,mem⟩:=f u v h d gap t a.latePlane g (by norm_num) eq
    exact ⟨_,Finset.mem_image_of_mem φ mem,identifies a _ (first_col g m ν) (recorded g t ne eq)⟩
  refine ⟨∅,by simp,?_⟩
  intro u v I Q V₀ U B a o h d _
  obtain ⟨l,q⟩:=a.shape n o h d
  exact (w ⟨_,_,l,h,d,q⟩).elim

end LineNormal
