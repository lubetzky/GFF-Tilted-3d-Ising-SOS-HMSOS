-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import Mathlib.Tactic

/-! # Exterior sign and charge of the normalized ordered field -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem allocatedField_exterior
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hU : ∀ v, SourceRGRawExteriorField (U v)) (l : SourceWord)
    {r : ℕ} (D : JetKernelOneStepColorDatum r) (a : ℂ) :
    SourceRGRawExteriorField
      (fun n α x => a * allocate l U (fun V => sourceRGRawColorContraction g r D V n α x)) := by
  have h (o : Fin l.length → Fin r) :=
    sourceRGRawColorContraction_exteriorField_of_slots g D (fun i => U (subword l o i))
      (fun i => hU (subword l o i))
  constructor
  · intro n α x π
    unfold allocate
    simp_rw [fun o => (h o).1 n α x π, mul_left_comm _ (↑π.sign : ℂ), ← Finset.mul_sum]
    ring
  · intro n α x hn
    unfold allocate
    simp only [fun o => (h o).2 n α x hn, mul_zero, Finset.sum_const_zero]

/-- Every positive-word receiving field retains the exterior permutation
sign and charge support through the actual allocation and normalization. -/
theorem orderedField_normalize_exteriorField_of_incoming
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hU : ∀ v, SourceRGRawExteriorField (U v)) (l : SourceWord) (ζ : ℂ) :
    SourceRGRawExteriorField (sourceRGRawNormalize ζ (orderedField g U l)) := by
  have hC := hU l
  have hS (d : JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawColorContraction_exteriorField_of_slots g d.datum (fun _ => U l) (fun _ => hC)
  have hB (r : ℕ) (D : JetKernelOneStepColorDatum (r + 2)) :=
    allocatedField_exterior g U hU l D ((r + 2).factorial : ℂ)⁻¹
  constructor
  · intro n α x π
    simp only [sourceRGRawNormalize, orderedField, hC.1 n α x π]
    simp_rw [fun d => (hS d).1 n α x π, fun r D => (hB r D).1 n α x π, tsum_mul_left]
    ring
  · intro n α x h
    simp only [sourceRGRawNormalize, orderedField, hC.2 n α x h]
    simp_rw [fun d => (hS d).2 n α x h, fun r D => (hB r D).2 n α x h, tsum_zero, add_zero, mul_zero]

end TiltedIsing.Impl.RG
