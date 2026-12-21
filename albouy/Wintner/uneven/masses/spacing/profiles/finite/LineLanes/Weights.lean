module

public import LineLanes.Limits

@[expose] public section
namespace LineLanes
open Data


lemma mem_keys {i : ℕ} (h : legal i) : i∈keys := by
  rw [←list_eq]
  have b:=h
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at b
  exact List.mem_filter.mpr ⟨List.mem_range.mpr b.1,h⟩

lemma costs {s : List Bundle} {p : Bundle} {d : ℕ}
    (h : budget d s) (m : p∈s) : ∃ l, light p l := by
  induction s generalizing d with
  | nil => simp at m
  | cons q s ih =>
    rw [budget,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|r
    · exact ⟨d,h.1⟩
    · exact ih h.2 r

structure Fits (i j : ℕ) : Prop where
  bound : legal (i+j)
  start : legal i
  same : part (i+j)=part i
  x : ix (i+j)=ix i+ix j
  y : iy (i+j)=iy i+iy j
  z : iz (i+j)=iz i+iz j


private lemma step18 {a b : ℕ} (h : a%18+b%18<18) :
    (a+b)/18 = a/18+b/18 ∧ (a+b)%18=a%18+b%18 := by omega

private lemma step9 {a b : ℕ} (h : a%9+b%9<9) :
    (a+b)/9 = a/9+b/9 ∧ (a+b)%9=a%9+b%9 := by omega

private lemma room {i j : ℕ} (h : degree i + weight j ≤ 17) :
    ix i + ix j < 18 ∧ iy i + iy j < 9 ∧ iz i + iz j < 9 := by
  have p : weight i + weight j ≤ 17 :=
    le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) h
  clear h
  unfold weight at p
  generalize ix i=x, iy i=y, iz i=z, ix j=X, iy j=Y, iz j=Z at *
  omega

private lemma interval {a b : ℕ} (h : a < 4374) (k : part (a+b) = part a) : a+b<4374 := by
  unfold part at k
  omega

lemma fits {i j : ℕ} (a : i<4374) (b : j<1458) (c : degree i + weight j ≤ 17) :
    Fits i j := by
  obtain ⟨hx,hy,hz⟩:=room c
  have u:=step18 (a:=i) (b:=j) hx
  have v : (i+j)/162=i/162+j/162 ∧ iy (i+j)=iy i+iy j := by
    have e := step9 (a:=i/18) (b:=j/18) hy
    rw [←u.1] at e
    simp only [Nat.div_div_eq_div_mul] at e
    exact e
  have w : (i+j)/1458=i/1458+j/1458 ∧ iz (i+j)=iz i+iz j := by
    have e:=step9 (a:=i/162) (b:=j/162) hz
    rw [←v.1] at e
    simp only [Nat.div_div_eq_div_mul] at e
    exact e
  have r : part (i+j)=part i := by unfold part;rw [w.1,Nat.div_eq_of_lt b,add_zero]
  have t : ix (i+j)=ix i+ix j := u.2
  have eq : degree (i+j)=degree i + weight j := by
    simp only [degree,weight,r,t,v.2,w.2]
    ring
  refine ⟨?_,?_,r,t,v.2,w.2⟩
  · simp only [legal,Bool.and_eq_true,decide_eq_true_eq,eq];exact ⟨interval a r,c⟩
  · simp only [legal,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨a,le_trans (Nat.le_add_right _ _) c⟩

lemma fits_of_mem {p : Bundle} {j : ℕ} (m : p∈laws) (h : j ∈ p.2) (a : ℕ × ℤ)
    (w : a ∈ p.1) : Fits a.1 j := by
  obtain ⟨l,s⟩:=costs bounded m
  rw [light,Bool.and_eq_true] at s
  have k:=List.all_eq_true.mp s.1 a w
  have t:=List.all_eq_true.mp s.2 j h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at k t
  exact fits k.1 t.1 (by omega)

end LineLanes
