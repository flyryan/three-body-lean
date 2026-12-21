module

public import LineBox.Band

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix

def rank (i : Label) : ℕ := i.val+1

def listed : List (ℕ×ℕ×ℕ×ℕ) :=
  [(1,2,3,4),
   (1,2,4,3),
   (1,3,2,4),
   (1,3,4,2),
   (1,4,2,3),
   (1,4,3,2),
   (2,1,3,4),
   (2,1,4,3),
   (2,3,1,4),
   (2,4,1,3),
   (3,1,2,4),
   (3,2,1,4)]

def collect (t : ℕ×ℕ×ℕ×ℕ) := Chosen ![t.1,t.2.1,t.2.2.1,t.2.2.2]

theorem ordering : ∀ i j k l : Label, i<l → i≠j → i≠k → j≠k → j≠l → k≠l →
    (rank i,rank j,rank k,rank l) ∈ listed := by decide +kernel

lemma each (cert : ∀ t ∈ listed, collect t) {π : LineCensus.Order}
    (v : π ∈ LineCensus.orders) : Chosen (rank ∘ π) := by
  classical
  have o : π 0 < π 3 := (Finset.mem_filter.mp v).2
  have m:=ordering (π 0) (π 1) (π 2) (π 3) o
    (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
  rw [show rank ∘ π = ![rank (π 0),rank (π 1),rank (π 2),rank (π 3)] by
    funext i; fin_cases i <;> rfl]
  intro m₀ a p
  exact cert _ m (m:=m₀) a p

def Near (m : Vec ℝ) := ∀ i, |m i-(rank i:ℝ)|≤tolerance

lemma increasing {m : Vec ℝ} (h : Near m) : StrictMono m := by
  intro i j ij
  change i.val < j.val at ij
  have d : ((rank i:ℝ)+1)≤(rank j:ℝ) := by
    exact_mod_cast (show rank i + 1 ≤ rank j by unfold rank;omega)
  have t : tolerance < 1/2 := by unfold tolerance;norm_num
  linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

lemma positive {m : Vec ℝ} (h : Near m) (i : Label) : 0<m i := by
  have d : (1:ℝ)≤(rank i:ℝ) := by exact_mod_cast (show 1 ≤ rank i by unfold rank;omega)
  have t : tolerance < 1 := by unfold tolerance;norm_num
  linarith [(abs_le.mp (h i)).1]

theorem conclude (cert : ∀ t ∈ listed, collect t) {m : Vec ℝ} (h : Near m)
    {s : ℝ} (hs : s≠0) : LineOpen.Restriction (fun i=>s*m i) := by
  apply LinePath.fixed
  · intro paired
    have n : Function.Injective (fun i=>s*m i) :=
      fun _ _ e=>(increasing h).injective (mul_left_cancel₀ hs e)
    rcases paired with a|a|a
    · exact n.ne (by decide : (0:Label)≠1) a.1
    · exact n.ne (by decide : (0:Label)≠2) a.1
    · exact n.ne (by decide : (0:Label)≠3) a.1
  · intro π f
    exact (each cert f (m:=m ∘ π) (fun i=>positive h (π i)) (fun i=>h (π i))).scale hs

end LineBox
