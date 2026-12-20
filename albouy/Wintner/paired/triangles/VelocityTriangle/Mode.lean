module

public import VelocityTriangle.Sides

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

/-- The sign convention follows Tilt.move. True is a plane reflection.
False is a half-turn. Use position differences so the frame may drift. -/
def signature (e:Fin 4 ≃ ι) (b:Bool) (x:Four.Row ι ℝ) : Prop :=
  (reading e x = 0 ↔ b=false) ∧
    ((x (e 1)-x (e 0)) ⨯₃ (x (e 2)-x (e 3))=0 ↔ b=true)

structure Mode (m:ι→ℝ) (e:Fin 4 ≃ ι) (b:Bool) (I:Set ℝ) (q v:ℝ→Four.Row ι ℝ) : Prop where
  equivalent : ∀ t∈I,signature e b (q t)
  matched : b=true → m (e 0)=m (e 1)
  action : ∃ (σ:Equiv.Perm ι) (n:V ℝ),
    Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧ σ (e 2)=e 3 ∧ σ (e 3)=e 2 ∧
    (σ (e 0)=if b then e 1 else e 0) ∧ (σ (e 1)=if b then e 0 else e 1) ∧ n ⬝ᵥ n=1 ∧
    ∀ t∈I,Four.Linked σ n b (q t) ∧ Four.Linked σ n b (v t)

theorem diagnose [Fintype ι] [DecidableEq ι]
    {m:ι→ℝ} {G:ℝ} {v:ℝ→Four.Row ι ℝ} {u:Four.Row ι ℝ}
    (e:Fin 4 ≃ ι) (hG:0<G) (hm:∀ l,0<m l)
    (op:IsOpen I) (conn:IsPreconnected I) (apart:∀t∈I,Four.Apart (q t))
    (dq:∀t∈I, HasDerivAt q (v t) t)
    (dv:∀t∈I,∀l,HasDerivAt (fun s=>v s l)
      (∑ r ∈ Finset.univ.erase l, ((G*m r) / (√((q t r-q t l) ⬝ᵥ (q t r-q t l)))^3)
        • (q t r - q t l)) t)
    (late:∀ᶠ t in atTop,t∈I)
    (limit:Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (s:u (e 1)=u (e 0)) (tri:(u (e 2)-u (e 0)) ⨯₃ (u (e 3)-u (e 0))≠0)
    (planar:∀ᶠ t in atTop,∃ h:V ℝ,h≠0 ∧ ∀ l r,(q t l-q t r) ⬝ᵥ h=0)
    (changing:¬Four.Plane I q) :
    m (e 2)=m (e 3) ∧ len (u (e 2)-u (e 0))=len (u (e 3)-u (e 0)) ∧
      ∃! b:Bool, Mode m e b I q v := by
  have all (i:ι):i=e 0 ∨ i=e 1 ∨ i=e 2 ∨ i=e 3 := by
    obtain ⟨k,rfl⟩:=e.surjective i
    fin_cases k <;> simp
  obtain ⟨m₀,σ,L,b,y,f,i,j,k,l,h,rel⟩:=Tern.moving_plane hG hm op conn apart dq dv late limit
    (e.injective.ne (by decide : (0:Fin 4)≠1)) s all tri planar changing
  have link:Four.Linked σ L b u:=limit_image limit (late.mono fun t r=>(rel t r).1)
  have same:∀ t∈I,signature e b (q t) := by
    intro t r
    obtain ⟨z,g⟩:=reverse_edge h e i j k l (rel t r).1
    exact pair_test _ e (apart t r) z g
  refine ⟨m₀,by rw [link (e 2) (e 0),move_length,i,k,apply_ite u,s,ite_self],
    b,⟨same,?_,σ,L,y,f,i,j,k,l,h,rel⟩,?_⟩
  · intro hb
    have v₀:=f (e 0)
    rw [k,ite_eq_left hb] at v₀
    exact v₀.symm
  · intro b' w
    obtain ⟨t,r⟩:=late.exists
    have k':=(w.equivalent t r).1.symm.trans (same t r).1
    cases b <;> cases b' <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false,iff_false,iff_true]

end VelocityTriangle
