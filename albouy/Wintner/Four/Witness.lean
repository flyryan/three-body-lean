module

public import Four.Fields
public import Four.Barycentric

/-! A rigidly labelled parallelogram follows at a tilting instant
even when the dependence is known only near that instant. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ}
    {C : Clock} {x y : Row ι C.FieldAt} {u : ℝ}

omit [Fintype ι] in
theorem Rows.leaves (a : Rows C q x) (b : Rows C v y)
    (diff : ∀ i, diffV C.tick (x i) = y i) (cq : ContinuousAt q C.instant)
    (cv : ContinuousAt v C.instant) (h : Tipped (q C.instant) (v C.instant)) :
    Leaves C.tick x := by
  obtain ⟨i,j,k,l,z⟩ := h
  refine ⟨i,j,k,l,?_⟩
  rw [diff,diff]
  intro e
  apply z
  have ct := continuousAt_pi.mp cq
  have dt := continuousAt_pi.mp cv
  exact ((((a j).sub (a i)).cross ((a k).sub (a i))).dot ((b l).sub (b i))).eq_at
    C.reads_zero e (cont_dot (cont_cross ((ct j).sub (ct i)) ((ct k).sub (ct i)))
      ((dt l).sub (dt i))) continuousAt_const

theorem Rows.depend (a : Rows C q x) {c : ι → ℝ} (bal : ∑ i, c i = 0)
    (zero : ∀ᶠ t in 𝓝 C.instant, ∑ i, c i • q t i = 0) :
    Depend C.tick x (fun i => C.embed (c i)) := by
  refine ⟨fun _ => C.constants _,?_,?_⟩
  · rw [←map_sum,bal,map_zero]
  have h := vec_sum (q:=fun t i => c i • q t i)
    (x:=fun i => C.embed (c i) • x i) (fun i => (a i).scale (C.reads_real (c i))) Finset.univ
  funext j
  exact ((h j).eq C.reads_zero).mpr ((zero.filter_mono C.near).mono fun _ h => congrFun h j)

omit [Fintype ι] in
theorem Rows.sums (a : Rows C q x) (cq : ContinuousAt q C.instant)
    {i j k l} (g : x i+x k = x j+x l) :
    q C.instant i + q C.instant k = q C.instant j + q C.instant l := by
  have d := continuousAt_pi.mp cq
  exact ((a i).add (a k)).eq_at ((a j).add (a l)) g ((d i).add (d k)) ((d j).add (d l))

section
variable {m c : Label → ℝ} {q v : ℝ → Row Label ℝ}

theorem Physical.witness (p : Physical m I q v) (hu : u ∈ I)
    (h : Tipped (q u) (v u)) (nz : ∃ i, c i ≠ 0) (bal : ∑ i, c i = 0)
    (zero : ∀ᶠ t in 𝓝 u, ∑ i, c i • q t i = 0) :
    ∃ i j k l, All i j k l ∧ m i = m k ∧ m j = m l ∧
      q u i + q u k = q u j + q u l ∧ v u i + v u k = v u j + v u l := by
  obtain ⟨C,rfl⟩ := Clock.exists_at u
  obtain ⟨x,y,a,b,d,s⟩ := p.field hu
  have cq := (p.first _ hu).continuousAt
  have cv := (p.second _ hu).continuousAt
  have t := a.leaves b d cq cv h
  obtain ⟨i,hi⟩ := nz
  obtain ⟨_,_,_,_,chart⟩ := (a.depend bal zero).chart ⟨i,(map_ne_zero _).mpr hi⟩ t.wide
  obtain ⟨j,k,l,r,H,m₁,m₂,P,Q⟩ := moving s t chart
  simp only [d] at Q
  exact ⟨j,k,l,r,H,C.embed.injective m₁,C.embed.injective m₂,a.sums cq P,b.sums cv Q⟩

end
end Four
