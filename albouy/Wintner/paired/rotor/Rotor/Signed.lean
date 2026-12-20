module

public import Rotor.Scale

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

lemma Frame.opposite (u : Frame e b r a w d f n) :
    Frame e b (-r) a w (-d) (-f) n := by
  have k : Ortho (-d) (-f) n := by
    constructor <;>
      simp only [neg_dotProduct,dotProduct_neg,map_neg,u.basis.nn,u.basis.ne,u.basis.nf,
        u.basis.en,u.basis.fn,u.basis.ef,u.basis.orient,neg_zero,neg_neg]
  refine ⟨u.axial,u.speed,k,by simp only [Pi.neg_apply,u.same],?_,?_⟩
  · rw [Pi.neg_apply,Pi.neg_apply,show -r (e 2)- -r (e 0)= -(r (e 2)-r (e 0)) by abel,u.first]
    module
  · rw [Pi.neg_apply,Pi.neg_apply,show -r (e 3)- -r (e 0)= -(r (e 3)-r (e 0)) by abel,u.other]
    split <;> module

lemma reading_scale (e : Fin 4 ≃ ι) (i : h≠0) (x : Four.Row ι ℝ) :
    reading e (h • x) = 0 ↔ reading e x = 0 := by
  simp only [reading,Pi.smul_apply,←smul_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,mul_eq_zero,i,false_or]

variable [Fintype ι]

lemma Target.scaled (i : h ≠ 0) (k : Target (fun l=>M l/|h|) e b r n 1) :
    Target M e b ((h/|h|) • r) n h := by
  obtain ⟨T,q,v,u,j,p⟩ := k
  have s:=abs_pos.mpr i
  refine ⟨_,_,_,scaled_future i u,?_,?_⟩
  · intro t e₀
    rw [reading_scale _ i,j _ ((lt_div_iff₀ s).mpr e₀)]
  · have f : Tendsto (fun t:ℝ=>t/|h|) atTop atTop:=tendsto_id.atTop_div_const s
    have l := (p.comp f).const_mul h
    rw [mul_one] at l
    apply l.congr'
    filter_upwards with t
    simp only [edge,Pi.smul_apply,←smul_sub,smul_dotProduct,smul_eq_mul,Function.comp_apply]

lemma Frame.target [DecidableEq ι] (g : Frame e b r a w d f n)
    (p : ∀ i,0<M i) (s : M (e 2)=M (e 3)) (c : b=true → M (e 0)=M (e 1)) (i : h≠0) :
    Target M e b r n h := by
  have p₀ (j) := div_pos (p j) (abs_pos.mpr i)
  have s₀ : M (e 2)/|h|=M (e 3)/|h|:=by rw [s]
  have c₀ (k : b=true) : M (e 0)/|h|=M (e 1)/|h|:=by rw [c k]
  rcases lt_or_gt_of_ne i with l|l
  · have t:=Target.scaled i (g.opposite.one p₀ s₀ c₀)
    rw [abs_of_neg l,div_neg,div_self i,neg_one_smul,neg_neg] at t
    exact t
  · have t:=Target.scaled i (g.one p₀ s₀ c₀)
    rw [abs_of_pos l,div_self i,one_smul] at t
    exact t

end Rotor
