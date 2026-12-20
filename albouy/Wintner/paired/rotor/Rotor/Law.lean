import Rotor.Ray
import ProbeAlways

noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

variable [Fintype ι] {G T : ℝ}

theorem track (g : Frame e b r a w d f n)
    (hm : ∀ i, 0<m i) (p : Four.Physical M I q v) (z : ¬Four.Plane I q)
    (late : ∀ᶠ t in atTop,t∈I) (l : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r))
    (u : Mode m e b I q v) :
    ∃! J, Motion m e b I q v r a w d f n J := by
  have same : m (e 2)=m (e 3) := by
    obtain ⟨σ,_,_,a,c,_⟩:=u.action
    exact (a (e 2)).symm.trans (congrArg m c)
  have k (t : ℝ) (i : t∈I) : area e d (q t) (v t) ≠ 0 := by
    have B:=VelocityTest.always p z u i
    rw [(g.axis u late l t i).1.inner,map_smul crossProduct,LinearMap.smul_apply,
      smul_dotProduct,smul_eq_mul] at B
    exact right_ne_zero_of_mul B
  obtain ⟨J,o⟩:=g.track p late l u hm same k
  obtain ⟨t,l⟩:=late.exists
  exact ⟨J,o,fun a x=>(x.fixed t l).symm.trans (o.fixed t l)⟩

/-- Every prescribed nonzero signed area rate occurs for the chosen frame.
The limiting height is forced to be −J/w, even for solutions on other rays. -/
theorem prescribe [DecidableEq ι] (g : Frame e b r a w d f n)
    (hG : 0<G) (hm : ∀ i,0<m i) (s : m (e 2)=m (e 3))
    (c : b=true → m (e 0)=m (e 1)) (j : J ≠ 0) :
    ∃ T q v, Future (fun i=>G*m i) T q v r ∧ Motion m e b (Ioi T) q v r a w d f n J := by
  have p (i) := mul_pos hG (hm i)
  have nz:=div_ne_zero (neg_ne_zero.mpr j) g.speed.ne'
  obtain ⟨T,q,v,H,o,m₀⟩:=g.target p (by rw [s]) (fun i=>by rw [c i]) nz
  obtain ⟨b',u,_⟩:=H.identify e hG hm r g.same g.transverse
  obtain ⟨t,k⟩:=exists_gt T
  have B : b'=b := by
    have u:= (u.equivalent t k).1.symm.trans (o t k)
    exact (show ∀ i j : Bool, (i=false ↔ j=false) → i=j by decide) b' b u
  subst b'
  obtain ⟨R,F,_⟩:=track g hm H.physical H.changes (eventually_gt_atTop _) H.linear u
  have k:=tendsto_nhds_unique F.offset m₀
  have r:=neg_injective ((div_left_inj₀ g.speed.ne').mp k)
  exact ⟨T,q,v,H,r ▸ F⟩

end Rotor
