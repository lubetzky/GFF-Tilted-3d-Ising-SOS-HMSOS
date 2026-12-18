-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareAction
import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! # Finite sign enumeration for the top-shell order-two diagrams

Here the four external fields carry the integer signs of their Fermi
characters. Their four constant complex prefactors multiply to one.
Each numerical coefficient counts signed slot selections before
spatial summation. The vertex factors are kept separately.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private def signBit (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

private def oddSite (x : Position) : Bool := (x.1 + x.2) % 2 == 1

private def paritySite (x : Position) : Position := (x.1 % 2, x.2 % 2)

private def cornerSign (x : Position) (c : ℕ) : ℤ :=
  signBit (match c with
    | 0 => 0
    | 1 => x.1
    | 2 => x.1 + x.2
    | _ => x.2)

private def orderSign : List ℕ → ℤ
  | [] => 1
  | i :: is => signBit (is.filter fun j => j < i).length * orderSign is

private def exteriorSignSum (sites : List Position) : ℤ :=
  ((List.range 4).permutations'.map fun cs =>
    orderSign cs * ((List.zipWith cornerSign sites cs).prod)).sum

private def contourSites : List Position :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)]

private def squareSites : List Position := [(0, 0), (1, 0), (0, 1), (1, 1)]

private def sexticTerms (d : Position) : List ℤ :=
  (((List.range 6).sublistsLen 2).filterMap fun
    | [i, j] =>
      let r := contourSites.getD i 0 - contourSites.getD j 0
      let ext := (List.range 6).filter fun k => k != i && k != j
      if r == d && oddSite r then
        some (-orderSign (ext ++ [i, j]) * exteriorSignSum (ext.map fun k => contourSites.getD k 0))
      else none
    | _ => none)

/-- Horizontal contour coefficients before the factor `1 / 32²`.
The vertical contour uses the coordinate exchange and the factor
`I³` from its three original bonds. -/
def topSexticSignTable : List (Position × ℤ) :=
  ([(0, -1), (0, 1), (-1, 0), (1, 0), (-1, -2), (1, -2), (-1, 2), (1, 2)] :
      List Position).map fun d => (d, (sexticTerms d).sum)

theorem topSexticSignTable_eq :
    topSexticSignTable =
      [((0, -1), 0), ((0, 1), 0), ((-1, 0), 32), ((1, 0), 0),
        ((-1, -2), -16), ((1, -2), 16), ((-1, 2), 0), ((1, 2), 0)] := by
  rfl

private def wedgeSign (sites : List Position) (fast : List ℕ) : ℤ :=
  let ext := (List.range 8).filter fun k => !fast.contains k
  orderSign (ext ++ fast) * exteriorSignSum (ext.map fun k => sites.getD k 0)

private def crosses (a b : ℕ) : Bool := a < 4 && 4 ≤ b

private def canonicalCorrelation (r a b : Position) : Position × Position :=
  let l := (paritySite (r - a), b - a)
  let h := (paritySite (r - b), a - b)
  if l.1.1 < h.1.1 ||
      (l.1.1 == h.1.1 && (l.1.2 < h.1.2 ||
        (l.1.2 == h.1.2 && (l.2.1 < h.2.1 ||
          (l.2.1 == h.2.1 && l.2.2 ≤ h.2.2))))) then l else h

private def pairedTerms (r : Position) (fast : List ℕ) : List ((Position × Position) × ℤ) :=
  let sites := squareSites ++ squareSites.map (· + r)
  let sg := wedgeSign sites fast
  let emit (g : ℤ) (a b c d : ℕ) : List ((Position × Position) × ℤ) :=
    let A := squareSites.getD a 0 - squareSites.getD (b - 4) 0
    let B := squareSites.getD c 0 - squareSites.getD (d - 4) 0
    if crosses a b && crosses c d && oddSite (A - r) && oddSite (B - r) && sg != 0 then
      [(canonicalCorrelation r A B, g * sg)]
    else []
  match fast with
  | [a, b, c, d] => emit 1 a b c d ++ emit (-1) a c b d ++ emit 1 a d b c
  | _ => []

private def pairedTermsAtParity (r : Position) : List ((Position × Position) × ℤ) :=
  ((List.range 8).sublistsLen 4).flatMap (pairedTerms r)

private def sumOnKey (terms : List ((Position × Position) × ℤ))
    (x : Position × Position) : ℤ :=
  ((terms.filterMap fun (d, c) => if d == x then some c else none)).sum

/-- Correlation coefficients for two plaquettes joined by two lines,
before the factor `1 / (2 * 16²)`. The second entry of each key is
the translating vector between the two lines. -/
def topPairedSignTable : List ((Position × Position) × ℤ) :=
  let terms := (squareSites.flatMap pairedTermsAtParity)
  let keys := (terms.map Prod.fst).eraseDups
  (keys.map fun x => (x, sumOnKey terms x)).filter fun x => x.2 != 0

theorem topPairedSignTable_eq :
    topPairedSignTable =
      [(((0, 1), (0, 0)), 32), (((1, 0), (0, 0)), -32), (((1, 0), (-2, 0)), 32),
        (((0, 1), (0, -2)), -32), (((0, 1), (-2, 0)), 32), (((0, 1), (-2, 2)), -16),
        (((0, 1), (-2, -2)), -16), (((1, 0), (0, -2)), -32),
        (((1, 0), (-2, 2)), 16), (((1, 0), (-2, -2)), 16)] := by
  rfl

private def singleCrossTerms (r : Position) (fast : List ℕ) :
    List ((Position × Position) × ℤ) :=
  let sites := squareSites ++ squareSites.map (· + r)
  let sg := wedgeSign sites fast
  let emit (g : ℤ) (a b c d : ℕ) : List ((Position × Position) × ℤ) :=
    let A := squareSites.getD a 0 - squareSites.getD (b - 4) 0
    let B := sites.getD c 0 - sites.getD d 0
    if crosses a b && !crosses c d && oddSite (A - r) && oddSite B && sg != 0 then
      [((paritySite (r - A), B), g * sg)]
    else []
  let pair (g : ℤ) (a b c d : ℕ) := emit g a b c d ++ emit g c d a b
  match fast with
  | [a, b, c, d] => pair 1 a b c d ++ pair (-1) a c b d ++ pair 1 a d b c
  | _ => []

/-- Terms with one cross line and one line within a vertex, grouped by
the cross-line parity class and the displacement of the other line. -/
def topSingleCrossSignTable : List ((Position × Position) × ℤ) :=
  let terms := squareSites.flatMap fun r => ((List.range 8).sublistsLen 4).flatMap
    (singleCrossTerms r)
  let keys := (terms.map Prod.fst).eraseDups
  (keys.map fun x => (x, sumOnKey terms x)).filter fun x => x.2 != 0

theorem topSingleCrossSignTable_eq : topSingleCrossSignTable = [] := by
  rfl

/-- Signed displacements in the one-plaquette horizontal kinetic jet. -/
def topKineticSignTable : List (Position × ℤ) :=
  ((List.range 4).sublistsLen 2).filterMap fun fast =>
    match fast, (List.range 4).filter (fun k => !fast.contains k) with
    | [i, j], [a, b] =>
      let d := squareSites.getD i 0 - squareSites.getD j 0
      let r := squareSites.getD a 0 - squareSites.getD b 0
      if oddSite d && r.1 != 0 then some (d, r.1 * orderSign [a, b, i, j])
      else none
    | _, _ => none

/-- For the first horizontal Majorana moment, both retained horizontal
bonds of one plaquette contract their opposite bond. This table is
before the bare plaquette coefficient `-1/16`. -/
theorem topKineticSignTable_eq : topKineticSignTable = [((-1, 0), -1), ((-1, 0), -1)] := by
  rfl

end TiltedIsing.Impl.Reference.GMT17Native
