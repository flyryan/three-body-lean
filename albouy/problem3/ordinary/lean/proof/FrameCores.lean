import FrameControl

/-! Open parameter sets for the full level and for the plane
perpendicular to the given angular momentum vector. -/
namespace Three.RealPhase.Data.Frame
noncomputable section
open MvPolynomial Filter Topology

variable {n : ℕ} {m : Data} {S : Set Snapshot} {z : Fin n → ℝ}
lemma open_params {v : Fin n → Phase} {s : Set (Fin n → ℝ)}
    (a : s∈𝓝 z)
    (k : ∀ w∈s, ∃ r, m.Valid r ∧ relative r∈work S ∧
       ∀ i, observe (relative r) (v i)=w i) : realizes (params v) (work S) := by
  intro f nf
  by_contra! bad
  apply nf
  apply independent a
  intro w t
  obtain ⟨r,u,p,h⟩ := k w t
  have e : (observe (relative r)).comp (params v)=eval w := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,params,eval₂Hom_C,read_scalar u,eval_C]
    · intro i
      rw [RingHom.comp_apply,params,eval₂Hom_X',eval_X]
      exact h i
  rw [←e]
  exact bad _ p

def full (m : Data) : Fin 8 → Phase :=
  ![Xcol 0,Xcol 1,Xcol 2,Ycol 0,Ycol 1,Ycol 2,az m,bz m]

theorem full_open (m : Data) (h : ℝ) (ℓ : V ℝ) :
    realizes (params (full m)) (work (m.shell h ℓ)) := by
  obtain ⟨A⟩ := axes ℓ
  obtain ⟨t,k⟩ := feasible m h A
  let x := t • A.i
  let y := A.j
  let z : Fin 8 → ℝ := ![x 0,x 1,x 2,y 0,y 1,y 2,0,0]
  let X := fun w : Fin 8 → ℝ => (![w 0,w 1,w 2] : V ℝ)
  let Y := fun w : Fin 8 → ℝ => (![w 3,w 4,w 5] : V ℝ)
  have u : ContinuousAt X z := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [X] <;> exact (continuous_apply _).continuousAt
  have v : ContinuousAt Y z := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [Y] <;> exact (continuous_apply _).continuousAt
  have g : Accept m h ℓ (X z) (Y z) (z 6) (z 7) := by
    rw [show X z=x by funext i;fin_cases i <;> rfl,show Y z=y by funext i;fin_cases i <;> rfl]
    exact k
  have c := nearby u v (continuous_apply 6).continuousAt (continuous_apply 7).continuousAt g
  apply open_params (m:=m) (s:={w | Accept m h ℓ (X w) (Y w) (w 6) (w 7)}) c
  intro w kw
  obtain ⟨r,b⟩ := (show Accept m h ℓ (X w) (Y w) (w 6) (w 7) from kw).lift
  refine ⟨r,b.shell.1,⟨Set.mem_image_of_mem _ b.shell,b.area,b.radial⟩,?_⟩
  intro i
  fin_cases i
  · exact congrFun b.rx 0
  · exact congrFun b.rx 1
  · exact congrFun b.rx 2
  · exact congrFun b.ry 0
  · exact congrFun b.ry 1
  · exact congrFun b.ry 2
  · exact b.ra
  · exact b.rb

def dot (p : V ℝ) (v : V Phase) := (sc ∘ p) ⋆₃ v
def planar (m : Data) (h : ℝ) (ℓ : V ℝ) := {r∈m.shell h ℓ | inPlane ℓ r}

variable {ℓ : V ℝ} (A : Axes ℓ)

def flat (m : Data) (A : Axes ℓ) : Fin 6 → Phase :=
  ![dot A.i Xcol,dot A.j Xcol,dot A.i Ycol,dot A.j Ycol,az m,bz m]

def lin (a b : ℝ) := (a/(A.i ⋆₃ A.i)) • A.i + (b/(A.j ⋆₃ A.j)) • A.j

lemma lin_i (a b : ℝ) : A.i ⋆₃ lin A a b=a := by
  rw [lin,dot_add,dot_mul,dot_mul,A.ij,mul_zero,add_zero,div_mul_cancel₀ _ (norm_positive A.hi).ne']
lemma lin_j (a b : ℝ) : A.j ⋆₃ lin A a b=b := by
  rw [lin,dot_add,dot_mul,dot_mul,dot_comm A.j A.i,A.ij,mul_zero,zero_add,
    div_mul_cancel₀ _ (norm_positive A.hj).ne']
lemma lin_l (a b : ℝ) : lin A a b ⋆₃ ℓ=0 := by
  rw [lin,add_dot,mul_dot,mul_dot,A.il,A.jl,mul_zero,mul_zero,zero_add]

lemma lin_cont (z : Fin 6 → ℝ) (i j : Fin 6) :
    ContinuousAt (fun w => lin A (w i) (w j)) z :=
  (cScale (((continuous_apply i).continuousAt).div continuousAt_const
     (norm_positive A.hi).ne') continuousAt_const).add
    (cScale (((continuous_apply j).continuousAt).div continuousAt_const
     (norm_positive A.hj).ne') continuousAt_const)

lemma read_dot {r : Snapshot} (g : m.Valid r) (v : V Phase) (d : V ℝ) :
    observe (relative r) (dot d v)=d ⋆₃ (observe (relative r) ∘ v) := by
  rw [dot,map_dot,show observe (relative r) ∘ (sc ∘ d)=d from funext fun _ => read_scalar g _]

theorem flat_open (m : Data) (h : ℝ) :
    realizes (params (flat m A)) (work (planar m h ℓ)) := by
  obtain ⟨t,k⟩ := feasible m h A
  let z : Fin 6 → ℝ := ![t*(A.i ⋆₃ A.i),0,0,A.j ⋆₃ A.j,0,0]
  let X := fun w : Fin 6 → ℝ => lin A (w 0) (w 1)
  let Y := fun w : Fin 6 → ℝ => lin A (w 2) (w 3)
  have xx : X z=t • A.i := by simp [X,z,lin,(norm_positive A.hi).ne']
  have yy : Y z=A.j := by simp [Y,z,lin,(norm_positive A.hj).ne']
  have g : Accept m h ℓ (X z) (Y z) (z 4) (z 5) := by rw [xx,yy];exact k
  have c := nearby (lin_cont A z 0 1) (lin_cont A z 2 3)
    (continuous_apply 4).continuousAt (continuous_apply 5).continuousAt g
  apply open_params (m:=m) (s:={w | Accept m h ℓ (X w) (Y w) (w 4) (w 5)}) c
  intro w kw
  obtain ⟨r,b⟩ := (show Accept m h ℓ (X w) (Y w) (w 4) (w 5) from kw).lift
  have r0 : r∈planar m h ℓ := ⟨b.shell,b.planar (lin_l A _ _) (lin_l A _ _)⟩
  refine ⟨r,b.shell.1,⟨Set.mem_image_of_mem _ r0,b.area,b.radial⟩,?_⟩
  intro i
  fin_cases i
  · change observe (relative r) (dot A.i Xcol)=w 0
    rw [read_dot b.shell.1,b.rx];exact lin_i A _ _
  · change observe (relative r) (dot A.j Xcol)=w 1
    rw [read_dot b.shell.1,b.rx];exact lin_j A _ _
  · change observe (relative r) (dot A.i Ycol)=w 2
    rw [read_dot b.shell.1,b.ry];exact lin_i A _ _
  · change observe (relative r) (dot A.j Ycol)=w 3
    rw [read_dot b.shell.1,b.ry];exact lin_j A _ _
  · exact b.ra
  · exact b.rb

end
end Three.RealPhase.Data.Frame
