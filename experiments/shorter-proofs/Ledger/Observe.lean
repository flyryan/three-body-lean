import Ledger.Seventh

open ThreeBody.Space.Tidal.Shooting.Wave
open Sparse
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Plan

def terms (t : List Term) : IO Unit := do
  for s in t do
    let m := s.mode
    IO.println s!"{m.a} {m.b} {m.c} {m.d} {m.e} {m.k} {m.i.toNat} {s.coeff.num} {s.coeff.den}"

def writeSeries (p : Series) : IO Unit := do
  for band in p.data do
    IO.println s!"band {band.order}"
    terms band.row.data

def writeLedger (l : Ledger) : IO Unit := do
  for s in l do
    IO.println s!"band {s.index}"
    for (k,row) in s.blocks do
      IO.println s!"group {k}"
      terms row.data

abbrev Log := Piece Seven.conf Seven.rates × IO Unit

def emit (n k w : ℕ) (c : Schedule) : Log :=
  let a := piece Seven.conf Seven.rates proposal n k w c
  (a,do
    IO.println "piece"
    writeSeries a.part.poly
    IO.println "dense"
    writeSeries a.value
    IO.println s!"error {a.part.cost.num} {a.part.cost.den}"
    writeLedger a.part.book)

def mergeLog (p q : Log) : Log :=
  (join p.1 q.1, p.2 *> q.2)

def logResult (p : Log) : Log :=
  let q := reduce p.1
  (q,do
    p.2
    IO.println "reduce"
    writeSeries q.value)

def observe : IO Unit := do
  IO.println "force"
  writeLedger (force Seven.rates gravity)
  let log := layout emit mergeLog logResult
  log.2
  if !(accepts log.1 gravity 37 (19/10^17)) then throw <| IO.userError "price test failed"

end ThreeBody.Space.Tidal.Shooting.Reduce.Plan

def main : IO Unit := ThreeBody.Space.Tidal.Shooting.Reduce.Plan.observe
