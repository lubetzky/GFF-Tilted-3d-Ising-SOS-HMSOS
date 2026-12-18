-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYChildDegreeCaps
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorRowDomination
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceSelfCount
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceCount
import Mathlib.Tactic

/-! # Signed unary roots from the fixed incoming marked word -/

public section

namespace TiltedIsing.Impl.RG

/-- The rescaled positive self-contraction row controls the outgoing
half-scale disc mass of the actual signed unary root. -/
theorem sourceRGRawColorContraction_selfRoots_discMass_of_incomingDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖)
    (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) :
    let X (d : JetKernelOneStepCanonicalSelfIndex) :=
      (Fin d.datum.external → JetLeg) × (Fin d.datum.external → ℤ × ℤ)
    Summable fun z : Σ d, X d =>
      let d := z.1.datum
      let n := d.external
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, z.2⟩ *
        ‖ζ⁻¹ ^ (n / 2) * sourceRGRawColorContraction g 1 d (fun _ => U) n z.2.1 z.2.2‖ := by
  classical
  intro X
  have hs := G.scale_pos
  obtain ⟨hF, hD, _⟩ :=
    sourceRGChildMassTerm_marked_degreeCaps_of_discMass U G.kappa_nonneg hρ hs hU True
  simp only [if_true] at hF hD
  have hMajor := (sourceRGRescaledSelfDifferenceWeight_summable_of_degreeMass G hρ ζ U
    hReserve hF hD).1
  apply hMajor.of_nonneg_of_le
  · intro z
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  · rintro ⟨⟨f, c, S, b⟩, α, x⟩
    let i : JetKernelOneStepCanonicalSelfIndex := ⟨f,c,S,b⟩
    let d := jetKernelOneStepDatumOfFiber (Nat.succ_pos 0)
      (fun _ : Fin 1 => f) (fun _ => f - c.val) S b
    let F := sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 U
    let N := ∑' y, if jetKernelOneStepWordColorMask (b.val 0) (fun t => (y t).1) then F y else 0
    have hN : 0 ≤ N := by
      apply tsum_nonneg
      intro y
      split
      · unfold F sourceRGChildMassTerm jetPositionWeight
        split_ifs <;> positivity
      · exact le_rfl
    have hi := (sourceRGCenteredColorInputs_of_completeDegreeMass
      (fun _ : Fin 1 => f) (fun _ => f - c.val) S 0 (fun _ => 0)
      κ s 0 (fun _ => U) (fun i hi => (hi (Fin.eq_zero i)).elim)
      (fun j => by rw [Fin.eq_zero j]; simpa only [eq_self_iff_true] using hF f)).1 b
    have hInput : CoefficientRgCenteredColorInputs d 0
        (fun j => Fin.cast (d.length j).symm 0) κ s 0 (fun _ => U) (fun _ => N) := by
      refine ⟨fun j hj => (hj (Fin.eq_zero j)).elim, fun j hj => (hj (Fin.eq_zero j)).elim, ?_⟩
      simpa only [d, N, F, sourceRGChildMassTerm,
        if_pos (show (0 : Fin 1) = 0 by rfl), if_true] using hi.markedMass
    have hRows := (d.sourceRescaledColorRowMass_of_inputs G 0
      (fun j => Fin.cast (d.length j).symm 0) (fun _ => U) (fun _ => N) (fun _ => hN) hInput).1
    have hNorm := sourceRGRawColorContraction_jetNorm_le_of_dominatedColorRows
      G d (fun _ => U) (fun _ => U) (fun _ _ _ => le_rfl) hRows α x
    have hhalf := sourceRGRescaledColorRowMass_normalized_half_le g (cΓ := cΓ)
      G.kappa_nonneg hρ.le hs ζ d (fun _ => U) α x
    let n := d.external
    let P := (ρ * Real.sqrt (s / 2)) ^ n / (n.factorial : ℝ)
    let A := sourceAnchoredAreaWeight κ (s / 2) 0 x
    have hP : 0 ≤ P * ‖ζ⁻¹‖ ^ (n / 2) * A := by
      unfold P A sourceAnchoredAreaWeight jetPositionWeight
      positivity
    have hJet : (s / 2) ^ jetWordOrder α * ‖sourceRGRawColorContraction g 1 d (fun _ => U) n α x‖ ≤
        sourceRGRescaledColorRowMass g s cΓ d (fun _ => U) α x :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith : s / 2 ≤ s) _) (norm_nonneg _)).trans hNorm
    change hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, α, x⟩ *
      ‖ζ⁻¹ ^ (n / 2) * sourceRGRawColorContraction g 1 d (fun _ => U) n α x‖ ≤ _
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hJet hP).trans hhalf)
    simp only [P, A, hmsosSampledSourceDiscWeight, norm_mul, norm_pow]
    ac_rfl

end TiltedIsing.Impl.RG
