-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedIntegrationTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorEraseTop
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSignedSum
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import Mathlib.Tactic

/-! # The initial positive-shell inputs in the two schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem foldedInitial_tsum_of_single {p : Fin 2 → Momentum} {I : Type*}
    (Q : JetKernel p) (K : I → JetKernel p) (hK : ∀ i, K i = JetKernel.zero p) :
    JetKernel.tsum (Sum.elim (fun _ : Unit => Q) K) = Q := by
  apply JetKernel.ext_value
  funext n a x
  let f : Unit ⊕ I → ℂ := Sum.elim (fun _ : Unit => Q.value n a x) (fun _ : I => 0)
  have h := (Summable.of_finite (f := fun i : Unit => f (.inl i))).tsum_sum
    (show Summable (fun i : I => f (.inr i)) from summable_zero)
  change (∑' i, (Sum.elim (fun _ : Unit => Q) K i).value n a x) = _
  calc
    _ = ∑' i, f i := by
      apply tsum_congr
      intro i
      cases i with
      | inl i => rfl
      | inr i => exact congrArg (fun U : JetKernel p => U.value n a x) (hK i)
    _ = _ := by simpa only [f, Sum.elim, Sum.elim_inl, Sum.elim_inr, tsum_zero, add_zero, tsum_fintype,
      Fintype.sum_unique] using h

/-- The actual folded input at the first positive shell consists of the
single fresh phased quartet. Every original inherited address still
occurs and contributes zero when the upper endpoint is zero. -/
theorem printedFixedRatioFolded_firstInput_tsum (E : InfraredShellData) (w z : ℕ → ℝ)
    (hz : |z 1| ≤ 1 / 96) (line cut : ℕ) :
    let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    JetKernel.tsum (S.input ζ 0).term = preparedParentPrintedQuarticKernel E 1 (w 1) := by
  intro S ζ
  let I := printedPreparedShellOneSeed E 0 (z 1)
  let Q := preparedParentPrintedQuarticKernel E 1 (w 1)
  have hI (i : I.Ix) : I.term i = JetKernel.zero chartCellFermi :=
    printedPreparedShellOneSeed_term_zero E (z 1) hz i
  have hf : S.fresh 1 = Q := by
    simp only [S, Q, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
      printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, lt_self_iff_false, ite_false]
  change JetKernel.tsum (Sum.elim (fun _ : Unit => S.fresh 1) I.term) = Q
  rw [hf]
  exact foldedInitial_tsum_of_single Q I.term hI

private theorem foldedInitial_integration_congr {p : Fin 2 → Momentum}
    (g g' : ℕ → JetKernelOneStepPairingData p) (j k : ℕ) (h : g j = g' k) (Q : JetKernel p) :
    (jetKernelCanonicalIntegration g).integration j Q =
      (jetKernelCanonicalIntegration g').integration k Q := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, h]

/-- At the matching positive shell the zero-seed physical output is
the canonical contraction of its single local quartet. -/
theorem printedFixedRatioTaylorZeroSeedV2_first_output
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (hz : z 0 = 0) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let g (k : ℕ) := sourceRGShellPairing D (criticalComplexShells D (fun k => (z k : ℂ)) true k)
    printedFixedRatioTaylorZeroSeedV2 D u z 0 =
      (jetKernelCanonicalIntegration g).integration 1 (jetLocalQuartic D.shell.p
        ((Δ : ℂ) * (u 1 : ℂ))) := by
  intro Δ g
  let ζ := (Δ * u 1 : ℝ)
  let Q := jetLocalQuartic D.shell.p (ζ : ℂ)
  have hLocal :
      (JetKernel.localize D.shell.p (infraredScale (jetPropagatorMarkShiftShell D.shell 1) 0)
        ⟨0, 0, (ζ : ℂ)⟩).add (JetKernel.zero D.shell.p) = Q := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite,
      JetKernel.zero, Q]
  let gR := fun k => criticalCanonicalReferencePairing D z (1 + k)
  change (jetKernelCanonicalIntegration gR).integration 0
      ((JetKernel.localize D.shell.p (infraredScale (jetPropagatorMarkShiftShell D.shell 1) 0)
        ⟨0, 0, (ζ : ℂ)⟩).add (JetKernel.zero D.shell.p)) =
    (jetKernelCanonicalIntegration g).integration 1 _
  rw [hLocal]
  have hQ : Q = jetLocalQuartic D.shell.p ((Δ : ℂ) * (u 1 : ℂ)) := by
    simp only [Q, ζ, Complex.ofReal_mul]
  rw [← hQ]
  have hg : gR 0 = g 1 := criticalCanonicalReferencePairing_eq_complex D z hz 1
  exact foldedInitial_integration_congr gR g 0 1 hg Q

/-- At the first positive shell the actual folded root family transports
to the zero-seed physical reference. The two normal masses justify
assembling the folded contraction before comparing it to the physical
integral. This statement is the seed step of the symbol induction. -/
theorem printedFixedRatioFolded_firstOutput_childTransport_of_mass
    (D : AdaptedInfraredCutoffData) (cut : {x : ℝ // 0 < x})
    (hcut : cut.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (E : InfraredShellData) (u z : ℕ → ℝ)
    (hz : z 0 = 0) (hguard : ∀ k ≤ 1, |z k| ≤ 1 / 96)
    {κ b s c₁ cΓ x κ' b' s' c₁' cΓ' x' : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hκ' : 0 < κ') (hb' : 0 < b')
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hreserve' : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ' / b') ≤ 1)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hx' : 0 ≤ x') (hsmall' : c₁' / cΓ' * x' ≤ 1) :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) cut hcut
    let Δ := |D'.A.toLinearEquiv.toLinearMap.det|
    let w : ℕ → ℝ := fun k => 4 * u k
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 2 2
    let V := S.input ζ 0
    let O := V.contract (S.pair 1)
    let U := jetLocalQuartic D'.shell.p ((Δ : ℂ) * (u 1 : ℂ))
    let g := sourceRGShellPairing D' (criticalComplexShells D' (fun k => (z k : ℂ)) true 1)
    JetKernelTreeShellControl (S.pair 1) κ s c₁ cΓ →
    JetKernelTreeShellControl g κ' s' c₁' cΓ' →
    (∑' i, (V.term i).normAt κ b s) ≤ ENNReal.ofReal x →
    (∑' i, (O.term i).normAt κ b (infraredScale E 2)) < ⊤ →
    U.normAt κ' b' s' ≤ ENNReal.ofReal x' →
    FoldedTaylorChildTransport D' E 1 (JetKernel.tsum O.term) (printedFixedRatioTaylorZeroSeedV2 D' u z 0) := by
  intro D' Δ w ζ S V O U g C C' hV hO hU
  let K := preparedParentPrintedQuarticKernel E 1 (w 1)
  have hSum : JetKernel.tsum V.term = K :=
    printedFixedRatioFolded_firstInput_tsum E w z (hguard 1 le_rfl) 2 2
  have hg : S.pair 1 = printedFixedRatioFoldedLine E w z 1 1 := by
    simp [S, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
      printedFixedRatioFoldedLineSchedule]
  let gF (k : ℕ) := printedFixedRatioFoldedLine E w z k 1
  have hEq : JetKernel.tsum O.term =
      (jetKernelCanonicalIntegration gF).integration 1 K := by
    calc
      _ = (jetKernelCanonicalIntegration (fun _ => S.pair 1)).integration 0 (JetKernel.tsum V.term) :=
        V.contract_tsum_of_finiteMass (S.pair 1) C hb
          (div_pos E.dStar.property (by positivity) : 0 < infraredScale E 2)
          (hV.trans_lt ENNReal.ofReal_lt_top) hO
      _ = _ := by
        rw [hSum]
        exact foldedInitial_integration_congr (fun _ => S.pair 1) gF 0 1 hg K
  have hEq' : printedFixedRatioTaylorZeroSeedV2 D' u z 0 =
      (jetKernelCanonicalIntegration (fun k => sourceRGShellPairing D'
        (criticalComplexShells D' (fun k => (z k : ℂ)) true k))).integration 1 U :=
    printedFixedRatioTaylorZeroSeedV2_first_output D' u z hz
  have C₀ : JetKernelTreeShellControl (gF 1) κ s c₁ cΓ := by
    change JetKernelTreeShellControl (printedFixedRatioFoldedLine E w z 1 1) κ s c₁ cΓ
    rw [← hg]
    exact C
  have hKN : K.ReferenceFlavorNeutral := preparedParentPrintedQuarticKernel_referenceFlavorNeutral E 1 _
  have hE : K.ExactMomentumSupport (chartCellSamplingRadius E 1) :=
    preparedParentPrintedQuarticKernel_exactMomentumSupport E le_rfl _
  have hK : K.normAt κ b s ≤ ENNReal.ofReal x := by
    rw [← hSum]
    exact (JetKernel.tsum_normAt_le _ _ _ _).trans hV
  have hU₀ : U = JetKernel.localize D'.shell.p 1 ⟨0, 0, ((Δ : ℂ) * (u 1 : ℂ))⟩ := by
    apply JetKernel.ext_value
    funext n a x
    simp [U, JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  have hEN : U.ExactMomentumSupport (jetEnlargedSamplingRadius D' 1) := by
    let _ : JetSamplingKernel := jetF54SamplingKernel D'
    rw [hU₀]
    exact JetKernel.localize_exactMomentumSupport D' 1 1 _
  have hUN : U.ReferenceFlavorNeutral := by
    rw [hU₀]
    exact JetKernel.localize_referenceFlavorNeutral _ _ _
  have hCU : FoldedTaylorChildTransport D' E 1 K U := by
    change FoldedTaylorChildTransport D' E 1
      (preparedParentPrintedQuarticKernel E 1 ((4 * u 1 : ℝ) : ℂ)) U
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact foldedTaylorFresh_childTransport D' E le_rfl _
  rw [hEq, hEq']
  exact foldedTaylorIntegration_transport_of_childSymbols D cut hcut E w z hz le_rfl hguard K
    C₀ hκ hb hκ' hb' hreserve hreserve' hx hsmall hK hE hKN hx' hsmall' U C' hU hEN hUN hCU

end TiltedIsing.Impl.Reference.GMT17Printed
