-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLocalization
public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
public import Mathlib.Order.Partition.Finpartition
public import TiltedIsing.External.Defs.GMT17NativePlaneSlot
public import TiltedIsing.External.Defs.GMT17NativePlaneWickDatum
public import TiltedIsing.External.Defs.GMT17NativePlaneSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneInternalSlots
public import TiltedIsing.External.Defs.GMT17NativePlaneExternalSign
public import TiltedIsing.External.Defs.GMT17NativePlanePfaffian
import Mathlib.Tactic

/-! # The connected plane shell update

At fixed insertion count, each datum assigns a positive even degree to
every vertex, injects the ordered surviving legs into distinct occurrence
slots, and assigns lattice positions and Majorana labels to the other
slots. The sign moves the surviving fields to the front in their output
order and preserves the input order of the fast fields.

The connected weight is a finite partition combination of Pfaffians.
In each Pfaffian, covariance entries joining different partition blocks
are zeroed, but the fast word retains its global order. Thus the signs
include any interleaving of the blocks. The logarithmic partition
coefficient is `(-1)^(b-1) (b-1)!` for `b` blocks.

The summable unit is the entire connected Pfaffian weight for a datum.
Both the finite Wick pairing cancellations and the cancellations over
partitions take place before any infinite sum. The no-fast contribution
is the linear carry of the prepared action. For higher insertion count
its cumulant is zero because it is independent of the fast field.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- The input leg in a slot, restored from the output or internal word. -/
noncomputable def planeDatumLeg {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (b : PlaneSlot D.degree) : Leg := by
  classical
  exact if h : b ∈ Set.range D.external then w (Classical.choose h)
    else D.internal ⟨b, h⟩

/-- The finite truncated expectation of the selected fast word.
Masking the covariance within each partition term is the partition
formula for the connected Wick weight. -/
noncomputable def planeConnectedPfaffian {s m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  let fast := planeInternalSlots D
  ∑ P : Finpartition (Finset.univ : Finset (Fin s)),
    (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) *
      planePfaffian (fun b c : PlaneSlot D.degree =>
        if P.part b.1 = P.part c.1 then C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0)
        fast.length fast

/-- The grouped positive-output connected coefficient for one datum.
The input kernels carry their ordered-word normalization. Projecting
the remaining word to an alternating kernel introduces `1/(2m+2)!`.
The external Fermi phases are stripped after the contraction. -/
noncomputable def planeWickTerm (C : Leg → Leg → ℂ) (prepared : PlaneKernel)
    {s m : ℕ} (w : Fin (2 * (m + 1)) → Leg) (D : PlaneWickDatum s m) : ℂ :=
  if (planeInternalSlots D).isEmpty then 0 else
    (((2 * (m + 1)).factorial : ℂ)⁻¹ * ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) *
      planeExternalSign D * planeConnectedPfaffian C D w *
        ∏ i : Fin s,
          prepared (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) *
            ∏ b : Fin (2 * (D.degree i + 1)),
              fermiPhase (planeDatumLeg D w ⟨i, b⟩).2 (planeDatumLeg D w ⟨i, b⟩).1

/-- Order `s+1` of the fast contribution in (6.52), including its
exponential coefficient. -/
noncomputable def planeRawConnectedOrder (j : ℕ) (K : PlaneKernel)
    (s m : ℕ) (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  ((s + 1).factorial : ℂ)⁻¹ *
    ∑' D : PlaneWickDatum (s + 1) m,
      planeWickTerm (planeCovariance j (planeRatio K)) (planePrepared K) w D

/-- The raw-position update retained for the absolute-convergence
comparison. The inner summability is over connected Pfaffians at raw
positions. At the top shell the inputs are bare and no earlier
renormalization differences enter the contraction. -/
def PlaneRawConnectedUpdate (j : ℕ) (K K' : PlaneKernel) : Prop :=
  ∀ m w,
    (∀ s : ℕ, Summable (fun D : PlaneWickDatum (s + 1) m =>
      planeWickTerm (planeCovariance j (planeRatio K)) (planePrepared K) w D)) ∧
    HasSum (fun s => planeRawConnectedOrder j K s m w) (K' m w - planePrepared K m w)

theorem planeRawConnectedUpdate_unique {j : ℕ} {K U V : PlaneKernel}
    (hU : PlaneRawConnectedUpdate j K U) (hV : PlaneRawConnectedUpdate j K V) : U = V := by
  funext m w
  exact sub_left_injective ((hU m w).2.unique (hV m w).2)

theorem planeWickTerm_zero (C : Leg → Leg → ℂ) {s m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (D : PlaneWickDatum (s + 1) m) :
    planeWickTerm C 0 w D = 0 := by
  simp [planeWickTerm]

theorem planeRawConnectedUpdate_zero (j : ℕ) : PlaneRawConnectedUpdate j 0 0 := by
  intro m w
  simp [planeRawConnectedOrder, planeWickTerm_zero]

/-- Coefficient form of the update with the linear carry exposed. -/
theorem planeRawConnectedUpdate_apply {j : ℕ} {K U : PlaneKernel}
    (h : PlaneRawConnectedUpdate j K U) (m : ℕ) (w : Fin (2 * (m + 1)) → Leg) :
    U m w = planePrepared K m w + ∑' s, planeRawConnectedOrder j K s m w := by
  have hsum := (h m w).2.tsum_eq
  rw [hsum, add_sub_cancel]

end TiltedIsing.Impl.Reference.GMT17Native
