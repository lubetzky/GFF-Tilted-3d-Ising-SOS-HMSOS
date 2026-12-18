-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStep

/-! # The finite lattice step on the canonical color and selection indices -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The actual canonical field-bearing row with a finite internal window. -/
@[expose] noncomputable def FiniteDatum.ofColor {s : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (U : SourceRGRawKernel)
    (window : Finset (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ))) :
    FiniteDatum JetLeg (ℤ × ℤ) d.external where
  siblings := s
  pairs := d.pairs
  family := d.family
  even i := Eq.mpr (congrArg Even (d.length i)) (d.even i)
  input := sourceRGRawMaskedInput d.family d.mask (fun _ => U)
  window := window

/-- Contracted pair count in the canonical vacuum row. -/
noncomputable abbrev vacuumPairs {s : ℕ} (d : SourceRGVacuumColorDatum s) :=
  firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack

/-- The actual canonical field-free row on the same occurrence carrier. -/
@[expose] noncomputable def FiniteDatum.ofVacuum {s : ℕ}
    (d : SourceRGVacuumColorDatum (s + 1)) (U : SourceRGRawKernel)
    (window : Finset (Fin (vacuumPairs d + vacuumPairs d) → JetLeg × (ℤ × ℤ))) :
    FiniteDatum JetLeg (ℤ × ℤ) 0 :=
  cast (congrArg (FiniteDatum JetLeg (ℤ × ℤ)) d.vacuum)
    { siblings := s
      pairs := vacuumPairs d
      family := d.family
      even := fun i => by rw [d.length]; exact d.even i
      input := sourceRGRawMaskedInput d.family d.mask (fun _ => U)
      window := window }

/-- The finite windows are taken on actual canonical self, branching and
vacuum rows. A vacuum row may be selected independently of the field rows. -/
structure LatticeWindow where
  self : (n : ℕ) → Finset {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n}
  branch : (n : ℕ) → Finset (Σ s : ℕ, {d : JetKernelOneStepColorDatum (s + 2) // d.external = n})
  vacuum : Finset (Σ s : ℕ, SourceRGVacuumColorDatum (s + 1))
  internal : (q : ℕ) → Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))

/-- Translate the internal seed to each external site and count overlaps once. -/
@[expose] noncomputable def LatticeWindow.internalAt (F : LatticeWindow)
    {n : ℕ} (x : Fin n → ℤ × ℤ) (q : ℕ) :
    Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin n =>
    (F.internal q).image fun z j => ((z j).1, (z j).2 + x i)

/-- Field-bearing output and the separately extracted connected scalar. -/
structure LatticeOutput where
  fields : SourceRGRawKernel
  vacuum : ℂ

/-- Evaluate one normalized finite shell on the lattice. The direct carry
is present once, and the already-normalized local endpoint is inserted
before the contractions. Vacuum rows stay outside the field output. -/
@[expose] noncomputable def Data.finiteLatticeStep {E : Type} (D : Data E) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (ζin : ℂ)
    (old endpoint : SourceRGRawKernel) (F : LatticeWindow) : LatticeOutput :=
  let U := normalizedInput ζin old endpoint
  let g := (D.pairing j h).value
  { fields := fun n α x => if n = 0 then 0 else U n α x +
      finiteStep g (F.self n) (fun d =>
        cast (congrArg (FiniteDatum JetLeg (ℤ × ℤ)) d.property)
          (FiniteDatum.ofColor d.val.datum U (F.internalAt x d.val.datum.pairs))) α x +
      finiteStep g (F.branch n) (fun d =>
        cast (congrArg (FiniteDatum JetLeg (ℤ × ℤ)) d.2.property)
          (FiniteDatum.ofColor d.2.val U (F.internalAt x d.2.val.pairs))) α x
    vacuum := finiteStep g F.vacuum
      (fun d => FiniteDatum.ofVacuum d.2 U (F.internal (vacuumPairs d.2)))
      Fin.elim0 Fin.elim0 }

end TiltedIsing.Impl.RG.Packet3

