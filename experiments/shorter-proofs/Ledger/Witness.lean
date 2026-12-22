module

public meta import Ledger.Literals
public meta import Lean.Elab.Term

/-! # Input data for the ordinary kernel checker

The four term elaborators insert lists and numbers. They cannot prove
a cancellation or validate an error bound. Each parcel is checked in Lean.
-/
public meta section
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Plan

open Lean Elab Term

private def atCell (i : Nat) : TermElabM Parcel := do
  let some p := Literal.cell i | throwError "no such harmonic parcel"
  return p

elab "inputRow% " i:num : term => do
  return Literal.jet (← atCell i.getNat).poly

elab "launchRow% " i:num : term => do
  return Literal.jet (← atCell i.getNat).dense

elab "ledgerRow% " i:num : term => do
  return Literal.book (← atCell i.getNat).book

elab "errorRow% " i:num : term => do
  return toExpr (← atCell i.getNat).cost

end ThreeBody.Space.Tidal.Shooting.Reduce.Plan
