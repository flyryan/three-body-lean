module

public import LineCensus.Ordered

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
variable {m X : Label→ℝ} {u : Row Label ℝ} {σ : Equiv.Perm Label}
  {x : V ℝ} {G κ : ℝ}

theorem reversal (p : ∀ i,0<m i) (s : StrictMono X) (h : Steady m X κ)
    (a : PairedOrder m) : Mirror X := by
  have u:=h.positive p s.injective
  let Y:=fun i=> -X (EqualStep.flip i)
  have b : Steady m Y κ := by
    have c:=(h.permutation EqualStep.flip).reflect
    have t: m ∘ EqualStep.flip=m:=funext (EqualStep.pair_iff.mpr a)
    rw [t] at c
    exact c
  have w : Chamber X Y := by
    intro i j
    simp only [Y,EqualStep.flip,Fin.revPerm_apply,neg_lt_neg_iff,s.lt_iff_lt,Fin.rev_lt_rev]
  intro i j
  have f:=(Steady.shift p w h b u i j).trans (Steady.shift p w h b u j j).symm
  have k:=mul_left_cancel₀ u.ne' f
  dsimp [Y] at k
  linarith

lemma of_straight (z : Straight u) : Flat u := by
  obtain ⟨d,y,w,l,o⟩:=z.choose
  have n : y≠0 := by intro v; have a:=o.fn; rw [v,zero_dotProduct] at a; exact zero_ne_one a
  exact ⟨y,n,fun i j=>by rw [l i j,smul_dotProduct,o.ef,smul_zero]⟩

theorem paired_order (g : 0<G) (p : ∀ i,0<m i) (a : Apart u)
    (l : Line x u) (e : x ⬝ᵥ x=1) (s : StrictMono (angle u x)) (b : PairedOrder m) :
    Realizable G m u ↔ Mirror (angle u x) := by
  have ne : x≠0 := by rintro rfl; simp at e
  constructor
  · intro k
    by_cases n : Independent (fun i=>G*m i) u
    · obtain ⟨T,q,v,r⟩:=k
      have f:=required g p ⟨r.physical,eventually_gt_atTop T,a,r.linear⟩
        ((eventually_gt_atTop T).mono r.planar) r.changes n
      exact ((moves_iff l e s).mp f.moves).2
    obtain ⟨w,r⟩:=(steady_iff l e _).mpr n
    exact reversal (fun i=>mul_pos g (p i)) s r
      ⟨congrArg (G*·) b.1,congrArg (G*·) b.2⟩
  intro h
  exact sufficient g p (.inl a) (of_straight ⟨x,ne,fun i j=>⟨_,l i j⟩⟩)
    ((moves_iff l e s).mpr ⟨b,h⟩)

/-- A turning motion on a line either uses reflected mass pairs with
matching outer gaps, or needs the unique central spacing for its order. -/
theorem alternative {I : Set ℝ} {q v : ℝ→Row Label ℝ}
    (g : 0<G) (p : ∀ i,0<m i) (r : Separate (fun i=>G*m i) I q v u)
    (late : ∀ᶠ t in atTop,Flat (q t)) (w : ¬Plane I q)
    (l : Line x u) (e : x ⬝ᵥ x=1) (s : StrictMono (angle u x)) :
    PairedOrder m ∧ Mirror (angle u x) ∨
      ¬PairedOrder m ∧ ∃ κ, Steady (fun i=>G*m i) (angle u x) κ := by
  by_cases n : Independent (fun i=>G*m i) u
  · exact .inl ((moves_iff l e s).mp (required g p r late w n).moves)
  obtain ⟨κ,z⟩:=(steady_iff l e _).mpr n
  by_cases b : PairedOrder m
  · exact .inl ⟨b,reversal (fun i=>mul_pos g (p i)) s z
      ⟨congrArg (G*·) b.1,congrArg (G*·) b.2⟩⟩
  exact .inr ⟨b,_,z⟩

end LineCensus
