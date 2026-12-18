-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionDegreeRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedSum
import Mathlib.Tactic

/-! # The complete positive unary correction order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- The one-child connected order is the carry plus the original proper
self-contractions after the finite word cutoff. Support outside the
bounded index vanishes coefficientwise. -/
theorem vacuumPlanarSpatial_correctionOrderRaw_zero_eq_carry_add_self_of_cutoff
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : SourceWord → Raw) (w : SourceWord) (cut n : ℕ)
    (he : Even (n+2)) (hn : n+2 ≤ 2*cut)
    (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt)
    (hK : ∀ k (a : Fin k → JetLeg) (z : Fin k → Pt), 2*cut < k → K w k a z = 0)
    (hAlt : jetKernelOneStepAlternating (K w (n+2)) α x = K w (n+2) α x) :
    vacuumPlanarSpatial_correctionOrderRaw g K w 0 (n+2) α x =
      K w (n+2) α x + ∑' z : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 z.datum (fun _ => K w) (n+2) α x := by
  classical
  let good (d : JetKernelOneStepColorDatum 1) :=
    (∀ i, d.degree i+2 ≤ 2*cut) ∧ d.external = n+2
  let row (d : JetKernelOneStepColorDatum 1) :=
    sourceRGRawColorContraction g 1 d (fun _ => K w) (n+2) α x
  let I := HmsosSampledShellRetainedColorIndex cut 1 (n+2)
  let e := hmsosSampledShell_retainedColorDatumEquiv (Nat.succ_pos 0) cut (n+2)
  have hsupport : Function.support row ⊆ {d | good d} := by
    intro d hd
    by_cases hx : d.external = n+2
    · refine ⟨?_, hx⟩
      intro i
      by_contra! h
      apply hd
      unfold row
      have hz := sourceRGRawColorContraction_eq_zero_of_slot g d (fun _ => K w) i
        (fun a z => hK _ a z (by rw [d.length]; exact h))
      rw [hz]
      rfl
    · exfalso
      apply hd
      change (if h : n+2 = d.external then _ else 0) = 0
      exact dite_eq_right (Ne.symm hx)
  have hsum : (∑' d, row d) = ∑ i : I, row (e i).val := by
    calc
      _ = ∑' d : {d // good d}, row d.val := (tsum_subtype_eq_of_support_subset hsupport).symm
      _ = ∑' i : I, row (e i).val := (e.tsum_eq (fun d => row d.val)).symm
      _ = _ := tsum_fintype _
  have hself : (∑' z : {z : JetKernelOneStepCanonicalSelfIndex // good z.datum}, row z.val.datum) =
      ∑' z : JetKernelOneStepCanonicalSelfIndex, row z.datum :=
    tsum_subtype_eq_of_support_subset (f := fun z : JetKernelOneStepCanonicalSelfIndex => row z.datum)
      (s := {z | good z.datum}) (fun z hz => hsupport (show z.datum ∈ Function.support row from hz))
  unfold vacuumPlanarSpatial_correctionOrderRaw
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, correctionAllocate_one]
  change (∑' d, row d) = K w (n+2) α x + ∑' z : JetKernelOneStepCanonicalSelfIndex, row z.datum
  rw [hsum]
  have h := vacuumPlanarSpatial_correctionUnary_eq_carry_add_self g (K w) cut n he hn α x
  exact h.trans (congrArg₂ (· + ·) hAlt hself)

end TiltedIsing.Impl.RG.Packet3

