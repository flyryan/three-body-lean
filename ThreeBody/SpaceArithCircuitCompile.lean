module

public import ThreeBody.SpaceArithCircuitRegistry

/-! # Compile the vector field once and share every repeated subexpression -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

structure Ready (s : Registry) (x : Formula) where
  out : Registry
  keeps : Extends s out
  has : Has out x

def emit (s : Registry) (x : Formula) (a : Instruction)
    (h : a.value symbolic symbols variableAt (resolve s.tape) = x) : Ready s x :=
  ⟨record s x a h,record_extends s x a h,record_has s x a h⟩

def combine (s : Registry) (op : Op) (p q : Formula) (hp : Has s p) (hq : Has s q) :
    Ready s (.bin op p q) :=
  emit s _ (.bin op (s.index p) (s.index q)) (by
    change op.act symbolic (address s.tape (s.index p)) (address s.tape (s.index q)) = _
    rw [hp.at_index.2,hq.at_index.2,symbolic_bin])

/-- Look up the whole subtree before descending into its children. -/
def compileOne (s : Registry) (x : Formula) : Ready s x :=
  match h : s.memo[x]? with
  | some k => ⟨s,Extends.refl s,k,h⟩
  | none =>
    match x with
    | .atom a => emit s _ (.atom a) (symbolic_atom a)
    | .bin op p q =>
      let l := compileOne s p
      let r := compileOne l.out q
      let z := combine r.out op p q (r.keeps p l.has) r.has
      ⟨z.out,(l.keeps.trans r.keeps).trans z.keeps,z.has⟩
termination_by structural x

structure ReadyList (s : Registry) (xs : List Formula) where
  out : Registry
  keeps : Extends s out
  has : ∀ x ∈ xs, Has out x

def ReadyList.cons {s : Registry} {y : Formula} {ys : List Formula}
    (a : Ready s y) (b : ReadyList a.out ys) : ReadyList s (y :: ys) :=
  ⟨b.out,a.keeps.trans b.keeps,by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact b.keeps _ a.has
    exact b.has _ h⟩

def compileList (s : Registry) (xs : List Formula) : ReadyList s xs :=
  match xs with
  | [] => ⟨s,Extends.refl s,by simp⟩
  | y :: ys =>
    let a := compileOne s y
    ReadyList.cons a (compileList a.out ys)
termination_by structural xs

def coordinates : List Coord :=
  (List.finRange 2).flatMap (fun i =>
    (List.finRange 3).flatMap (fun j =>
      (List.finRange 4).map (fun k => Sum.inl (i,j,k)))) ++
    (List.finRange 2).map Sum.inr

lemma enumerated (i : Coord) : i ∈ coordinates := by
  rcases i with ⟨i,j,k⟩|i
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
        ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩⟩⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

def compiled := compileList Registry.empty (coordinates.map target)

def program : Tape := compiled.out.tape

def location (i : Coord) : ℕ := compiled.out.index (target i)

lemma location_spec (i : Coord) : location i < program.size ∧ address program (location i) = target i :=
  (compiled.has _ (List.mem_map.mpr ⟨i,enumerated i,rfl⟩)).at_index

theorem program_spec {α : Type} (A : Ops α) (P : Params α) (v : Coord → α) (i : Coord) :
    read A (run A P v program) (location i) = field A P v i := by
  rw [← eval_address,(location_spec i).2,target_spec]

end Circuit

end Arithmetic

end ThreeBody.Space
