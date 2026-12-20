import FamilyWords

/-! Within a prescribed ideal, all shorter words being known,
membership at the next length is invariant under permutations. -/
namespace Three.RealPhase.Data.Axes
noncomputable section
variable {D : Fin 3 → Phase → Phase} {m : Data}
  {P : Ideal Phase} {f : Phase} {n : ℕ}
  (s : ∀ i, m.Spin (unit i) (D i))
  (b : ∀ w : Word, w.length<n → act D w f∈P)
include s b

lemma swap (u : Word) (i j : Fin 3) (w : Word) (l : u.length+(i::j::w).length≤n) :
    act D (u++i::j::w) f∈P ↔ act D (u++j::i::w) f∈P := by
  have r (k : Fin 3) : act D u (D k (act D w f))∈P := by
    have t := b (u++k::w) (by
      simp only [List.length_cons,List.length_append] at l ⊢
      omega)
    rw [join] at t
    exact t
  rw [join,join]
  have a : act D u (D i (D j (act D w f)))-act D u (D j (D i (act D w f)))∈P := by
    rw [←sub s,exchange s,combine,add s,add s,scalar s,scalar s,scalar s]
    exact P.add_mem (P.add_mem (P.mul_mem_left _ (r 0)) (P.mul_mem_left _ (r 1)))
      (P.mul_mem_left _ (r 2))
  change act D u (D i (D j (act D w f)))∈P ↔ act D u (D j (D i (act D w f)))∈P
  exact ⟨fun t => by simpa only [sub_sub_cancel] using P.sub_mem t a,
    fun t => by simpa only [sub_add_cancel] using P.add_mem a t⟩

lemma permute {w v : Word} (e : w.Perm v) : ∀ u : Word, u.length+w.length≤n →
    (act D (u++w) f∈P ↔ act D (u++v) f∈P) := by
  induction e with
  | nil => exact fun _ _ => Iff.rfl
  | cons i _ ih =>
    intro u k
    have t := ih (u++[i]) (by
      simp only [List.length_append,List.length_cons,List.length_nil] at k ⊢
      omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using t
  | swap i j w => exact fun u k => swap s b u j i w k
  | trans a _ ih jh =>
    intro u k
    exact (ih _ k).trans (jh _ (by rwa [←a.length_eq]))

end
end Three.RealPhase.Data.Axes
