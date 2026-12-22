import DoubleOrbit

/-! Transfer from any germ through the specified data, even when
the supplied motion has a very short time interval. -/
namespace Three.DoubleLocal
noncomputable section
open RealPhase RealPhase.Data DoubleOrbit DoubleCode DoubleProduct
open Outward.Example Filter Topology Set
variable {I J : Set ℝ} {p w p' w' : ℝ → Triple}

def pair (p w : ℝ → Triple) (t : ℝ) : Fin 2 → Snapshot :=
  ![(p t,w t),(p (2*t),w (2*t))]

lemma readings (p w : ℝ → Triple) (t : ℝ) :
    Sampled.readings p w 0 rates t = pair p w t := by
  funext i
  fin_cases i <;> simp [Sampled.readings,pair,rates]

lemma common (c : m.CartesianMotion I p w) (d : m.CartesianMotion J p' w')
    (i : 0∈I) (j : 0∈J) (x : p 0=p' 0) (y : w 0=w' 0) :
    ∀ᶠ t in 𝓝 (0:ℝ),Sampled.point t (pair p w t)=Sampled.point t (pair p' w' t) := by
  have op := c.op.inter d.op
  have conn := (c.interval.convex.inter d.interval.convex).isPreconnected
  have cut {z} {K : Set ℝ} (a : m.Motion K z) (h : I ∩ J ⊆ K) : m.Motion (I ∩ J) z :=
    ⟨op,conn,fun _ r => a.ok _ (h r),fun _ r => a.dif _ (h r)⟩
  have z : (0:ℝ)∈I ∩ J := ⟨i,j⟩
  filter_upwards [(Sampled.times_open op).mem_nhds (Sampled.zero_mem z rates)] with t h
  rw [←readings,←readings]
  apply congrArg (MvPolynomial.eval (R:=ℝ) (σ:=Sampled.Var 2))
  funext k
  rcases k with _|⟨a,b⟩
  · simp [Sampled.mark]
  have e := TailFixed.same (cut c.project inter_subset_left) (cut d.project inter_subset_right)
    z (h a) (by rw [x,y])
  simp only [Sampled.mark,Option.elim_some,Sampled.readings,relative]
  rw [e]

theorem exact_ideal (c : m.CartesianMotion I p w) (i : 0∈I) (x : p 0=P) (y : w 0=V₀)
    (f : Code) :
    (∀ᶠ t in 𝓝 (0:ℝ), Sampled.point t (pair p w t) f=0) ↔
      ∀ t r,FastGrid.On level r → Sampled.point t r f=0 := by
  constructor
  · intro h
    obtain ⟨J,p',w',d,ray,u,v,_⟩ := Outward.Example.realized
    apply germ d ray u v f
    filter_upwards [h,common c d i (ray self_mem_Ici) (x.trans u.symm) (y.trans v.symm)]
      with t a b
    rwa [Sampled.watch,readings,←b]
  intro h
  filter_upwards [(Sampled.times_open c.op).mem_nhds (Sampled.zero_mem i rates)] with t a
  rw [←readings]
  exact h t _ ((FastGrid.sample c (stays c i x y) 0 rates).stays t a)

end
end Three.DoubleLocal
