-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitStepTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceAlternation
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderSymmetry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.JetKernelQuarticRelativeRows
import TiltedIsing.Impl.RG.DensityPhysicalTrimPairing

/-! # Receiving weighted coordinates of a positive-lag physical unit -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- At the birth shell the prepared unit is entirely local. Its
centered weighted representative is zero before the signed contraction. -/
theorem Item5PrimitivePrefix.withUnitSource_birth_centeredPairing_zero
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (hz : (B.history 0).2 = 0) (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2) :
    HmsosSampledSourceCenteredPairingAt (physicalNativeShellChart A) k
      (fun n α x => ((B.withUnitSource k e a b).sourcePrepared k [e]) n α
        (fun l => x l + anchor e)) 0 := by
  rw [B.withUnitSource_sourcePrepared_birth hz k e a b]
  intro t r φ _ _ ψ
  let γ (u v : Fin 2) : ℂ := if u = a ∧ v = b then 1 else 0
  have h (α : Fin (2*t+2) → JetLeg) (x : Fin (2*t+2) → Pt) :
      sourceLocal e γ (2*t+2) α (fun l => x l + anchor e) * ψ α x = 0 := by
    by_cases ht : t = 0
    · subst t
      by_cases hs : (fun i => (α i).2) = (fun _ => JetMultiIndex.zero) ∧ x = 0
      · have ho : jetWordOrder α = 0 := (jetDerivativeWord_order_eq_zero_iff _).mpr hs.1
        simp [ψ, sourceRGRawOutgoingLowTest, ho, hs.2]
      · apply mul_eq_zero.mpr
        left
        apply item5_sourceLocal_eq_zero_of_unsupported
        rintro ⟨ha, hx⟩
        refine hs ⟨ha, ?_⟩
        funext i
        exact add_right_cancel (by simpa only [Pi.zero_apply, zero_add] using congrFun hx i)
    · simp [sourceLocal, liftBilinear, sourceRGRawSector, ht]
  change (∀ α, Summable (fun x => sourceLocal e γ (2*t+2) α
    (fun l => x l + anchor e) * ψ α x) ∧ Summable (fun x => (0 : ℂ) * ψ α x)) ∧
      (∑ α, ∑' x, sourceLocal e γ (2*t+2) α (fun l => x l + anchor e) * ψ α x) =
        ∑ α, ∑' x, (0 : ℂ) * ψ α x
  simp [h]

/-- The selected carry and contracted block give a weighted representative
of the next prepared unit in the receiving shell's field units. A
finite bilinear mass pays the sampled trim on the outgoing region. -/
theorem Item5PrimitivePrefix.withUnitSource_succ_weightedRepresentative_of_bilinearMass_atWeight
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∀ {κ : ℝ}, 0 < κ →
    ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false))
    {j k : ℕ} (_hk : k < j) (e : CoefficientRgEdge) (a b : Fin 2) {ρ : ℝ},
    (B.history (j + 1)).2 = B.outgoing j →
    ∀ (R W : SourceRGRawKernel) (vCarry vContract : SourceRGRawSourceSpace),
    let center (K : SourceRGRawKernel) : SourceRGRawKernel :=
      fun n α x => K n α (fun l => x l + anchor e)
    let U := (B.withUnitSource k e a b).sourcePrepared j [e]
    let C := sourceRGRawMarkedContraction (B.paired j) (B.sourcePrepared j []) U
    let ζ := 1 + B.outgoing j
    let Z := sourceRGRawNormalize ζ (sourceRGRawAdd U C)
    let weight := sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1))
    HmsosSampledSourceCenteredPairingAt D j (center U) R →
    HmsosSampledSourceCenteredPairingAt D (j + 1) (center (sourceRGRawNormalize ζ C)) W →
    SourceRGRawExteriorField Z →
    (∀ l α, Summable (Z (2 * l + 2) α)) →
    sourceBilinearMass κ (infraredScale D.shell j) (bilinear e Z) < ⊤ →
    (∀ i, vCarry i = (weight i : ℂ) *
      sourceRGRawNormalize ζ R (2 * i.1 + 2) i.2.1 i.2.2) →
    (∀ i, vContract i = (weight i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2) →
    SourceRGRawExteriorField R → SourceRGRawExteriorField W →
    (∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, R n α x = 0) →
    (∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, W n α x = 0) →
    let R' := sourceRGRawAdd (sourceRGRawNormalize ζ R) W
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (center ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e])) R' ∧
      (∀ i, (vCarry + vContract) i = (weight i : ℂ) * R' (2 * i.1 + 2) i.2.1 i.2.2) ∧
      SourceRGRawExteriorField R' ∧
      ∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, R' n α x = 0 := by
  intro D
  intro κ hκ B j k hk e a b ρ hζ R W vCarry vContract
    center U C ζ Z weight hIncoming hContract hExtZ hRowsZ hMass hCarry hCoord hR hW hRdeg hWdeg R'
  obtain ⟨hPair, hv, hExt, hDeg⟩ :=
    hmsosSampledSourceCenteredPairingAt_succ_of_exteriorContractedRepresentative
      D j ζ (center U) R (center (sourceRGRawNormalize ζ C)) W
      hIncoming hContract κ ρ vCarry vContract
      hCarry hCoord hR hW hRdeg hWdeg
  have hNorm : center Z =
      sourceRGRawAdd (sourceRGRawNormalize ζ (center U)) (center (sourceRGRawNormalize ζ C)) := by
    funext n α x
    exact mul_add _ _ _
  rw [B.withUnitSource_sourcePrepared_succ_eq_normalizedCarry hk e a b hζ]
  change HmsosSampledSourceCenteredPairingAt D (j + 1)
    (center ((physicalKernelChart A false).sourceR (j + 1) e Z)) R' ∧ _
  rw [← hNorm] at hPair
  exact ⟨HmsosSampledSourceCenteredPairingAt.trans
    (physicalSourceR_centeredPairing_of_bilinearMass_atWeight A hκ j e Z hExtZ hRowsZ hMass) hPair, hv, hExt, hDeg⟩

/-- The finite-cap form follows from the identity at every positive spatial weight. -/
theorem Item5PrimitivePrefix.withUnitSource_succ_weightedRepresentative_of_bilinearMass
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
    ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false))
    {j k : ℕ} (_hk : k < j) (e : CoefficientRgEdge) (a b : Fin 2) {ρ : ℝ},
    (B.history (j + 1)).2 = B.outgoing j →
    ∀ (R W : SourceRGRawKernel) (vCarry vContract : SourceRGRawSourceSpace),
    let center (K : SourceRGRawKernel) : SourceRGRawKernel :=
      fun n α x => K n α (fun l => x l + anchor e)
    let U := (B.withUnitSource k e a b).sourcePrepared j [e]
    let C := sourceRGRawMarkedContraction (B.paired j) (B.sourcePrepared j []) U
    let ζ := 1 + B.outgoing j
    let Z := sourceRGRawNormalize ζ (sourceRGRawAdd U C)
    let weight := sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1))
    HmsosSampledSourceCenteredPairingAt D j (center U) R →
    HmsosSampledSourceCenteredPairingAt D (j + 1) (center (sourceRGRawNormalize ζ C)) W →
    SourceRGRawExteriorField Z →
    (∀ l α, Summable (Z (2 * l + 2) α)) →
    sourceBilinearMass κ (infraredScale D.shell j) (bilinear e Z) < ⊤ →
    (∀ i, vCarry i = (weight i : ℂ) *
      sourceRGRawNormalize ζ R (2 * i.1 + 2) i.2.1 i.2.2) →
    (∀ i, vContract i = (weight i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2) →
    SourceRGRawExteriorField R → SourceRGRawExteriorField W →
    (∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, R n α x = 0) →
    (∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, W n α x = 0) →
    let R' := sourceRGRawAdd (sourceRGRawNormalize ζ R) W
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (center ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e])) R' ∧
      (∀ i, (vCarry + vContract) i = (weight i : ℂ) * R' (2 * i.1 + 2) i.2.1 i.2.2) ∧
      SourceRGRawExteriorField R' ∧
      ∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, R' n α x = 0 := by
  intro D
  exact ⟨1, zero_lt_one, fun hκ _ => Item5PrimitivePrefix.withUnitSource_succ_weightedRepresentative_of_bilinearMass_atWeight A hκ⟩

end TiltedIsing.Impl.RG.Packet3
