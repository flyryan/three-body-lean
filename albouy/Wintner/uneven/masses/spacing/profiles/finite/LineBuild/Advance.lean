module

public import LineBuild.Limit

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} [Fintype I] {d : Table I A} {y z : Flight I A} {r w : A} {n : ℕ} {b : Bank A}

variable {u v : Triple A⟦X⟧} {s t : Triple A}

def advance (b : Bank A) (d : Table I A) (y : Flight I A)
    (s t : Triple A) (u : Triple A⟦X⟧) : Triple A⟦X⟧ :=
  ⟨update b s.x t.x u.x (scan d.ax (load d y u)),
   update b s.y t.y u.y (scan d.ay (load d y u)),
   update b s.z t.z u.z (scan d.az (load d y u))⟩

def Seeds (u : Triple A⟦X⟧) (s t : Triple A) : Prop :=
  Seed u.x s.x t.x ∧ Seed u.y s.y t.y ∧ Seed u.z s.z t.z

lemma origins (b : Bank A) (d : Table I A) (y : Flight I A)
    (s t : Triple A) (u : Triple A⟦X⟧) :
    Seeds (advance b d y s t u) s t :=
  ⟨seed_update b,seed_update b,seed_update b⟩

omit [Fintype I] in
lemma Seeds.pair {u v : Triple A⟦X⟧} (l : Seeds u s t) (r : Seeds v s t) :
    Together 0 u v := by
  have e {x y : A⟦X⟧} {a w : A} (h : Seed x a w) (j : Seed y a w) : Agree 0 x y := by
    intro i b
    rw [show i=0 by omega,h.1,j.1]
  exact ⟨e l.1 r.1,e l.2.1 r.2.1,e l.2.2 r.2.2⟩

lemma updating (b : Bank A) (d : Table I A) (s t : Triple A)
    (e : Same n y z) (h : Together n u v) :
    Together (n+1) (advance b d y s t u) (advance b d z s t v) :=
  ⟨common_update b h.xeq (Shared.scan d.ax (e.load h d)),
   common_update b h.yeq (Shared.scan d.ay (e.load h d)),
   common_update b h.zeq (Shared.scan d.az (e.load h d))⟩

lemma advance_iff (b : Bank A) (y : Flight I A) :
    advance b d y s t u=u ↔ Seeds u s t ∧ Drive d u (load d y u) := by
  have both : advance b d y s t u=u ↔
      (advance b d y s t u).x=u.x ∧ (advance b d y s t u).y=u.y ∧
      (advance b d y s t u).z=u.z := by
    constructor
    · intro r;rw [r];exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨a,c,e⟩
      cases u
      simp only [advance] at a c e ⊢
      rw [a,c,e]
  rw [both]
  simp only [advance,step_iff]
  constructor
  · rintro ⟨⟨u₁,g⟩,⟨u₂,h⟩,⟨u₃,i⟩⟩
    exact ⟨⟨u₁,u₂,u₃⟩,g,h,i⟩
  · rintro ⟨⟨u₁,u₂,u₃⟩,g,h,i⟩
    exact ⟨⟨u₁,g⟩,⟨u₂,h⟩,⟨u₃,i⟩⟩

end

end LineBuild
