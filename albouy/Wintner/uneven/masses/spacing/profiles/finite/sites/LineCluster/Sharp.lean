module

public import LineCluster.Symmetric

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


variable {r : ℝ}

def skewed (a b t : ℝ) : Label → ℝ :=
  ![margin a b-t*outerFactor a b,loss a b a+t*innerFactor a b,
    loss a b a-t*innerFactor a b,margin a b+t*outerFactor a b]

lemma skewed_central (x : 0<a) (y : 0<b) (t : ℝ) :
    Central (skewed a b t) a b a := by
  rw [central_test x y]
  simp only [side,middleGap,skewed,Matrix.cons_val]
  constructor <;> ring

lemma positive_interval (x : 0<a) (y : 0<b) (u : 0<margin a b) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t∈Ioo 0 ε, ∀ i,0<skewed a b t i := by
  obtain ⟨h,k⟩:=coefficients x y
  have v:=h.trans k
  have w:=loss_pos x y x
  let ε:=min (margin a b/outerFactor a b) (loss a b a/innerFactor a b)
  refine ⟨ε,lt_min (div_pos u v) (div_pos w h),?_⟩
  rintro t ⟨p,q⟩ i
  obtain ⟨s,r⟩:=lt_min_iff.mp q
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl
  · exact sub_pos.mpr ((lt_div_iff₀ v).mp s)
  · exact add_pos w (mul_pos p h)
  · exact sub_pos.mpr ((lt_div_iff₀ h).mp r)
  exact add_pos u (mul_pos p v)

lemma skewed_unique (x : 0<a) (y : 0<b) {i j : Label} (d : i≠j) :
    Set.Subsingleton {t : ℝ | skewed a b t i=skewed a b t j} := by
  let c : Label → ℝ:= ![-outerFactor a b,innerFactor a b,-innerFactor a b,outerFactor a b]
  have u : Function.Injective c := by
    obtain ⟨r,s⟩:=coefficients x y
    intro k l e
    rcases LinePencil.labels k with rfl|rfl|rfl|rfl <;>
      rcases LinePencil.labels l with rfl|rfl|rfl|rfl <;>
      first | rfl | simp only [c,Matrix.cons_val] at e;linarith
  intro p g q t
  have f (k : Label) : skewed a b p k-skewed a b q k=(p-q)*c k := by
    rcases LinePencil.labels k with rfl|rfl|rfl|rfl <;>
      simp only [c,skewed,Matrix.cons_val] <;> ring
  have z : (p-q)*(c i-c j)=0 := by
    rw [mul_sub,←f,←f,show skewed a b p i=skewed a b p j from g,
      show skewed a b q i=skewed a b q j from t,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (u.ne d)))

lemma many_skewed (x : 0<a) (y : 0<b) (u : 0<margin a b) :
    ∃ m : Label→ℝ, (∀ i,0<m i) ∧ Function.Injective m ∧ Central m a b a := by
  obtain ⟨ε,h,g⟩:=positive_interval x y u
  let bad : Label→Label→Set ℝ :=
    fun i j=>{t | i≠j ∧ skewed a b t i=skewed a b t j}
  have z (i j : Label) : (bad i j).Finite := by
    by_cases d : i=j
    · simp [bad,d]
    exact (skewed_unique x y d).finite.subset (fun _ e=>e.2)
  have v : (⋃ i,⋃ j,bad i j).Finite :=
    Set.finite_iUnion fun i=>Set.finite_iUnion (z i)
  obtain ⟨t,h₀,q⟩:=(Set.Ioo_infinite h).exists_notMem_finite v
  refine ⟨_,g t h₀,fun i j k=>?_,skewed_central x y t⟩
  exact Classical.byContradiction fun e=>q
    (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,e,k⟩⟩)

theorem sharp (e : Cut r) (x : 0<a) (y : 0<b) :
    (∃ m : Label→ℝ,(∀ i,0<m i) ∧ Function.Injective m ∧ Central m a b a) ↔ b<r*a := by
  constructor
  · rintro ⟨m,p,_,g⟩
    simpa using strict e p x y x g
  intro h
  exact many_skewed x y ((e.test x y).mpr h)

#print axioms bracket
#print axioms sharp
#print axioms criterion
#print axioms central_test

end

end LineCluster
