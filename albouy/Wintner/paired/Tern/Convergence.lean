module

public import Tern.Distances

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

lemma remove_scale (h:Tendsto (fun s:ℝ=>s • x s) atTop (𝓝 0)):
    Tendsto x atTop (𝓝 0):=by
  have e:=tendsto_inv_atTop_zero.smul h
  rw [smul_zero] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  exact inv_smul_smul₀ a.ne' _

/-- At infinity, bound the displacement error on every edge, and the
error of the pair on the smaller scale 1/s. -/
def Aligned (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (q:ℝ→Row ι ℝ) (o i:ι):Prop:=
  (∀ l r, Tendsto (fun s:ℝ=>defect π Z b (q (s^3)) l r) atTop (𝓝 0)) ∧
  Tendsto (fun s:ℝ=>s • defect π Z b (q (s^3)) o i) atTop (𝓝 0)

variable [Fintype ι]

lemma Twins.aligned (g:Twins m u o i j k π b) (p:∀l,0<m l) (a:Z ⬝ᵥ Z=1)
    (t:Tendsto (fun s:ℝ=>s • (Harbor.edge q o i (s^3) -
        move Z false (Harbor.edge q o i (s^3)))) atTop (𝓝 0))
    (l:Tendsto (fun s:ℝ=>group m u o j q (s^3)-move Z b (group m u o k q (s^3)))
      atTop (𝓝 0)): Aligned π Z b q o i:=by
  have v:Tendsto (fun s:ℝ=>s • defect π Z b (q (s^3)) o i) atTop (𝓝 0):=by
    simpa only [defect,g.pair_edge,Harbor.edge] using t
  have f:=remove_scale (x:=fun s:ℝ=>defect π Z b (q (s^3)) o i) v
  have e (r:ι): Tendsto (fun s:ℝ=>centered m u o π Z b (q (s^3)) r) atTop (𝓝 0):=by
    rcases g.all r with h|h|h|h
    · subst r
      simpa only [(g.center_pair p _ Z).1,smul_zero] using
        (tendsto_const_nhds (x:=-share m i o)).smul f
    · subst r
      simpa only [(g.center_pair p _ Z).2,smul_zero] using
        (tendsto_const_nhds (x:=share m o i)).smul f
    · subst r
      simpa only [group,g.unique_mean (p j),g.swap.unique_mean (p k),centered,g.left] using l
    subst r
    have y:=reverse_limit (x:=fun s:ℝ=>group m u o j q (s^3))
      (y:=fun s:ℝ=>group m u o k q (s^3)) a b l
    simpa only [group,g.unique_mean (p j),g.swap.unique_mean (p k),centered,g.right] using y
  exact ⟨fun l r=>by simpa only [subtract_centers,sub_zero] using (e r).sub (e l),v⟩

open Skiff
theorem at_infinity (d:Quad u o i j k) (p:Study m I q v u):
    ∃ Z W N:V ℝ,∃ b:Bool,∃ π:Equiv.Perm ι,
      StudyView m u o i q v Z W N (field m u o Z) ∧
      Twins m u o i j k π b ∧ Aligned π Z b q o i:=by
  obtain ⟨Z,x,h,_,n⟩:=Reed.indices d p
  obtain ⟨W,N,y⟩:=photograph d.apex (h o j k d.apex).1 x.unit
  have a:=orient d p x y.toView
  have l:=Reed.straight x.toCompass n
  obtain ⟨c,g,r⟩:=horizontal d p a y h
  obtain ⟨b,rfl⟩:∃b,c=parity b:=by
    rcases g.swap with j|⟨j,_⟩
    · exact ⟨false,j⟩
    exact ⟨true,j⟩
  obtain ⟨π,f⟩:=permutation d p.run.mass b g
  exact ⟨Z,W,N,b,π,a,f,f.aligned p.run.mass x.unit (on_axis a l) (two_legs d p a y h l b g r)⟩

end Tern
