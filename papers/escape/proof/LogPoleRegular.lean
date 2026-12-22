import LogPoleSubring

/-! Removing a preserved denominator with reduced zero set from a logarithmic derivative. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {A : Type*} [CommRing A] [IsDomain A] {D : A → A} {S T : Subring A}
  {u v x y f a b c z t : A}


def Reduced (S : Subring A) (u : A) : Prop :=
  ∀ {x}, x∈S → ∀ n : ℕ, Multiple S u (x^n) → Multiple S u x

def Clears (S : Subring A) (u x : A) : Prop := ∃ n : ℕ, u^n*x∈S

omit [IsDomain A] in
lemma nat_mem (S : Subring A) (m : ℕ) : (m:A)∈S := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ];exact S.add_mem ih S.one_mem

lemma reduced_step (r : Reduced S u) (j : u≠0)
    (h : u*x∈S) (i : ℕ) (k : Multiple S u ((u*x)^i)) : x∈S := by
  obtain ⟨y,e,l⟩ := r h i k
  rwa [mul_left_cancel₀ j l]

lemma remove [IsNoetherianRing S] (d : Law D) (w : Stable S D)
    (a : u∈S) (j : u≠0) (r : Reduced S u) (h : Multiple S u (D u))
    (k : f∈S) (e : D f=b*f) (n : f≠0) (p : Clears S u b) : b∈S := by
  obtain ⟨m,l⟩ := p
  induction m with
  | zero => rwa [pow_zero,one_mul] at l
  | succ m ih =>
    apply ih
    have v : Multiple S (u^(m+1)) (D (u^(m+1))) := by
      obtain ⟨t,q,i⟩ := h
      exact ⟨(m+1:A)*t,S.mul_mem (S.add_mem (nat_mem S _) S.one_mem) q,by
        rw [powerD d,i,pow_succ];ring⟩
    obtain ⟨i,y⟩ := log_sub d w (S.pow_mem a (m+1)) v k l
      (by rw [e,mul_assoc]) n
    rw [pow_succ',mul_assoc] at l
    obtain ⟨x,hx,g⟩ := y
    rw [pow_succ',mul_assoc] at g
    exact reduced_step r j l i ⟨u^m*x,S.mul_mem (S.pow_mem a _) hx,by rw [g,mul_assoc]⟩

end
end Three.LogPole
