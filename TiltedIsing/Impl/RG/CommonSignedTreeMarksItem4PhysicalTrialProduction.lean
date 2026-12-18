-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCurvature
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalLiftNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalPullback
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReverseContact
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTaylorBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTrialReference
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalUniformPaths
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidPrescribedDifferential
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import Mathlib.Tactic

/-! # Comparison at the compatible physical history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The generated normalized locals and the generated incoming ratios
give precisely the sampled shell multiplier at every observation shell. -/
theorem physicalItem4_trialShells_eq_production (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) :
    let D := physicalKernelChart A false
    let z j := KernelChart.z (PhysicalT2BulkHistory.state A V j).1
    criticalComplexShells (physicalNativeShellChart A) z false = PhysicalT2BulkHistory.shells A V := by
  intro D z
  let v₀ := jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0))
  funext j
  let h := (PhysicalT2BulkHistory.state A V j).1
  have hz (k : ℕ) (hk : k ≤ j) : physicalShellRatio h k = z k := by
    simp only [physicalShellRatio, dite_eq_left hk]
    exact congrArg Prod.snd
      (D.referenceGenerated_prefix_eq (physicalT2ReferenceScalar A) V v₀ j ⟨k, Nat.lt_succ_of_le hk⟩)
  have hZ := criticalComplexCumulativeNormalization_congr_prefix (j - 1)
    (fun k hk => hz k (hk.trans (Nat.sub_le _ _)))
  change criticalComplexShells (physicalNativeShellChart A) z false j =
    criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false j
  funext w p
  unfold criticalComplexShells
  rw [hz j le_rfl, hZ]

/-- Agreement of the independent trial quartics with the generated
quartics through shell j identifies every incoming ratio and the
outgoing ratio at the same observation. -/
theorem physicalItem4_trialRatios_eq_production_of_quartics (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) {J : ℕ} (t : ℂ) (x : Item4Trial J)
    (h : ∀ k : Fin (J + 1), item4TrialQuartic t x k =
      ((PhysicalT2BulkHistory.state A V k.val).1 (Fin.last k.val)).1.2.2) :
    ∀ n ≤ J + 1, item4TrialRatios A t x n = KernelChart.z (PhysicalT2BulkHistory.state A V n).1 := by
  let D := physicalNativeShellChart A
  let q (k : ℕ) := ((PhysicalT2BulkHistory.state A V k).1 (Fin.last k)).1.2.2
  let l := physicalT2ExtendPrefix (item4TrialQuartic t x)
  have hl (k : ℕ) (hk : k ≤ J) : l k = q k := by
    dsimp only [l]
    rw [physicalT2ExtendPrefix, dite_eq_left hk]
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  have hZ (n : ℕ) (hn : n ≤ J + 1) :
      criticalComplexScalarHistory D l n = criticalComplexScalarHistory D q n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [criticalComplexScalarHistory, criticalComplexScalarHistory]
      | succ n =>
        rw [criticalComplexScalarHistory_succ_eq_prefix, criticalComplexScalarHistory_succ_eq_prefix]
        have hQ : (fun k : Fin (n + 1) => l k.val) = fun k => q k.val :=
          funext fun k => hl k (by have := k.isLt; omega)
        have hR : (fun k : Fin (n + 1) => criticalComplexScalarHistory D l k.val) =
            fun k : Fin (n + 1) => criticalComplexScalarHistory D q k.val :=
          funext fun k => ih k k.isLt (k.isLt.le.trans hn)
        rw [hQ, hR]
  intro n hn
  exact (hZ n hn).trans (physicalItem4_causalRatios_eq_generated A V n)

/-- At the compatible history, evaluate the trial recursion with the
generated normalized locals and incoming ratios from the same physical
endpoint. The outgoing normalized action agrees on the adapted slow
carrier. The finite-mass conditions are those of the physical 
comparison on that carrier. -/
theorem physicalItem4_trialSampled_eq_production_of_norms
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (J : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let N := PhysicalT2BulkHistory.normalized A V
    let q k : Item4TrialQuadratic := ((H.localCoefficients k).nu, (H.localCoefficients k).slope)
    let l k := (H.localCoefficients k).quartic
    let z k := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ j ≤ J, SourceRGShellBounds D j κ c₁ cΓ (g j)) →
    (∀ j ≤ J + 1, (N j).FiniteAt κ ρ (infraredScale D.shell j) ∧
      (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt κ ρ (infraredScale D.shell j)) →
    (∀ j ≤ J, ∃ x : ℝ, 0 ≤ x ∧ (c₁/cΓ)*x ≤ 1 ∧
      (PhysicalT2BulkHistory.input A V j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x ∧
      (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ
        (infraredScale D.shell j) ≤ ENNReal.ofReal x) →
    Quotient.mk (sourceRGActionSetoid D (J + 1))
      ((item4TrialSampledRaw A V q l z J).normalize (1 + z (J + 1))) =
    Quotient.mk (sourceRGActionSetoid D (J + 1)) (N (J + 1)) := by
  intro D g H N q l z hReserve hShell hFinite hInput
  have h := PhysicalT2BulkHistory.sampledAction_of_norms A V (J + 1) hκ hρ hReserve
    (fun j hj => hShell j (Nat.le_of_lt_succ hj)) hFinite
    (fun j hj => hInput j (Nat.le_of_lt_succ hj)) (J + 1) le_rfl
  refine Eq.trans ?_ h.symm
  let V' : JetKernel D.shell.p := V
  have hH : item4TrialSampledHistory q l z = H := rfl
  have hG : criticalComplexShells D z false = g := physicalItem4_trialShells_eq_production A V
  have hRaw : (item4TrialSampledRaw A V q l z J : JetKernel D.shell.p) =
      sourceRGGaussianStep D g J (sourceRGSampledSourceFreeInput D g H V' J) := by
    change sourceRGGaussianStep D (criticalComplexShells D z false) J
      (sourceRGSampledSourceFreeInput D (criticalComplexShells D z false)
        (item4TrialSampledHistory q l z) V' J) = _
    rw [hG, hH]
  have hNorm : H.normalization J = 1 + z (J + 1) := rfl
  have hStep := coefficientRgSampledIntegratedKernel_succ D g H V' J
  exact congrArg (Quotient.mk (sourceRGActionSetoid D (J + 1)))
    ((congrArg (fun B : JetKernel D.shell.p => B.normalize (1 + z (J + 1))) hRaw).trans
      (by rw [hStep, hNorm]))

private theorem item4TrialSampledRaw_congr_prefix (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (J : ℕ)
    {q q' : ℕ → Item4TrialQuadratic} {l l' z z' : ℕ → ℂ}
    (hQ : ∀ k ≤ J, q k = q' k) (hL : ∀ k ≤ J, l k = l' k) (hZ : ∀ k ≤ J, z k = z' k) :
    item4TrialSampledRaw A V q l z J = item4TrialSampledRaw A V q' l' z' J := by
  let D := physicalNativeShellChart A
  let a (u : ℕ → ℂ) k := sourceRGShellPairing D (criticalComplexShells D u false k)
  let H := item4TrialSampledHistory q l z
  let H' := item4TrialSampledHistory q' l' z'
  letI sampler : JetSamplingKernel := jetF54SamplingKernel D
  have hA (k : ℕ) (hk : k ≤ J) : a z k = a z' k := by
    have hC := criticalComplexCumulativeNormalization_congr_prefix (j := k - 1)
      (fun i hi => hZ i (hi.trans ((Nat.sub_le k 1).trans hk)))
    apply congrArg (sourceRGShellPairing D)
    funext w p
    simp only [criticalComplexShells, hZ k hk, hC]
  have hLoc (k : ℕ) (hk : k ≤ J) : H.localCoefficients k = H'.localCoefficients k := by
    simp only [H, H', item4TrialSampledHistory, hQ k hk, hL k hk]
  have hDiv (k : ℕ) (hk : k < J) : H.normalization k = H'.normalization k := by
    simp only [H, H', item4TrialSampledHistory, hZ (k + 1) (Nat.succ_le_of_lt hk)]
  have hTrim := canonicalIrrelevantFlow_congr_prefix D.shell V J (g := a z) (g' := a z')
    (H := H) (H' := H') (fun k hk => hA k hk.le) (fun k hk => hLoc k hk.le) hDiv
  change (jetKernelCanonicalIntegration (a z)).integration J
    ((jetKernelCanonicalIntegration (a z)).flowInput D.shell H V J) =
    (jetKernelCanonicalIntegration (a z')).integration J
    ((jetKernelCanonicalIntegration (a z')).flowInput D.shell H' V J)
  rw [canonicalIntegration_congr_step J (hA J le_rfl)]
  unfold JetKernelIntegration.flowInput
  rw [hLoc J le_rfl]
  exact congrArg (fun R => (jetKernelCanonicalIntegration (a z')).integration J
    ((JetKernel.localize D.shell.p (infraredScale D.shell J) (H'.localCoefficients J)).add R)) hTrim

/-- Identify a finite trial at the compatible physical solution.
The trial and generated normalized local histories agree through the
observation shell. Their causal outgoing ratios agree as well.
The normalized output is the physical action on the adapted slow carrier.
The consumer supplies the all-depth comparison at the original
endpoint: the Gram reserve, shell bounds through `J`, finiteness of both
normalized histories through `J + 1`, and common small-input bounds for both
prepared inputs through `J`. -/
theorem physicalItem4_trialAtCompatibleSolution_of_norms
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (J : ℕ)
    (t : ℂ) (x : Item4Trial J) {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let N := PhysicalT2BulkHistory.normalized A V
    let l := physicalT2ExtendPrefix (item4TrialQuartic t x)
    let z := item4TrialRatios A t x
    (∀ k ≤ J, (item4TrialQuadratic x k).1 = (H.localCoefficients k).nu ∧
      (item4TrialQuadratic x k).2 = (H.localCoefficients k).slope ∧ l k = (H.localCoefficients k).quartic) →
    (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ j ≤ J, SourceRGShellBounds D j κ c₁ cΓ (g j)) →
    (∀ j ≤ J + 1, (N j).FiniteAt κ ρ (infraredScale D.shell j) ∧
      (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt κ ρ (infraredScale D.shell j)) →
    (∀ j ≤ J, ∃ x : ℝ, 0 ≤ x ∧ (c₁/cΓ)*x ≤ 1 ∧
      (PhysicalT2BulkHistory.input A V j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x ∧
      (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ
        (infraredScale D.shell j) ≤ ENNReal.ofReal x) →
    Quotient.mk (sourceRGActionSetoid D (J + 1))
      ((item4TrialSampledRaw A V (item4TrialQuadratic x) l z J).normalize (1 + z (J + 1))) =
    Quotient.mk (sourceRGActionSetoid D (J + 1)) (N (J + 1)) := by
  intro D g H N l z hMatch hReserve hShell hFinite hInput
  let q' k : Item4TrialQuadratic := ((H.localCoefficients k).nu, (H.localCoefficients k).slope)
  let l' k := (H.localCoefficients k).quartic
  let z' k := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  have hL (k : Fin (J + 1)) :
      item4TrialQuartic t x k = ((PhysicalT2BulkHistory.state A V k.val).1 (Fin.last k.val)).1.2.2 := by
    have h := (hMatch k.val (Nat.le_of_lt_succ k.isLt)).2.2
    dsimp only [l] at h
    rw [physicalT2ExtendPrefix, dite_eq_left (Nat.le_of_lt_succ k.isLt), Fin.eta] at h
    cases k using Fin.cases with
    | zero => exact h
    | succ k => exact h
  have hZ (k : ℕ) (hk : k ≤ J + 1) : z k = z' k :=
    physicalItem4_trialRatios_eq_production_of_quartics A V t x hL k hk
  have hQ (k : ℕ) (hk : k ≤ J) : item4TrialQuadratic x k = q' k :=
    Prod.ext (hMatch k hk).1 (hMatch k hk).2.1
  have hRaw := item4TrialSampledRaw_congr_prefix A V J hQ
    (fun k hk => (hMatch k hk).2.2) (fun k hk => hZ k (hk.trans (Nat.le_succ J)))
  rw [hRaw, hZ (J + 1) le_rfl]
  exact physicalItem4_trialSampled_eq_production_of_norms A V J hκ hρ hReserve hShell hFinite hInput

/-- The physical production recursion started at the prepared sampled
input agrees as a full kernel with the prescribed sampled contraction
on its compatible locals and ratios. The sampled recursion starts with
the fixed trim of the original kernel. -/
theorem physicalItem4_sampledRaw_eq_production_of_preparedInitial
    (A : AdaptedInfraredCutoffData) (V₀ V : JetKernel A.shell.p) (J : ℕ) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let q k : Item4TrialQuadratic := ((H.localCoefficients k).nu, (H.localCoefficients k).slope)
    let l k := (H.localCoefficients k).quartic
    let z k := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    V = item4TrialTaylorEndpoint A V₀ (q 0) (l 0) →
      item4TrialSampledRaw A V₀ q l z J = PhysicalT2BulkHistory.raw A V J := by
  intro D g H q l z hV
  let U : JetKernel D.shell.p := V₀
  let K := sourceRGSampledSourceFreeInput D g H U
  let S := coefficientRgSampledIntegratedKernel D g H U
  let N := PhysicalT2BulkHistory.normalized A V
  have hStep (j : ℕ) : S (j + 1) = (sourceRGGaussianStep D g j (K j)).normalize (H.normalization j) :=
    coefficientRgSampledIntegratedKernel_succ D g H U j
  have hRead (j : ℕ) : PhysicalT2BulkHistory.raw A V j =
      sourceRGGaussianStep D g j (PhysicalT2BulkHistory.input A V j) :=
    PhysicalT2BulkHistory.raw_eq A V j
  have hRec (j : ℕ) : PhysicalT2BulkHistory.input A V j = K j := by
    induction j with
    | zero =>
      have hFirst : PhysicalT2BulkHistory.input A V 0 = V :=
        physicalT2_firstInput A V (jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0)))
      exact hFirst.trans hV
    | succ j ih =>
      letI sampler : JetSamplingKernel := jetF54SamplingKernel D
      let L := JetKernel.localize D.shell.p (infraredScale D.shell (j + 1)) (H.localCoefficients (j + 1))
      have hP : PhysicalT2BulkHistory.input A V (j + 1) = L.add ((N (j + 1)).trim D.shell (j + 1)) :=
        PhysicalT2BulkHistory.input_succ A V j
      have hS : K (j + 1) = L.add ((S (j + 1)).trim D.shell (j + 1)) :=
        sourceRGSampledSourceFreeInput_eq_add_trim D g H U (j + 1)
      have hN : N (j + 1) = S (j + 1) :=
        (congrArg (fun B : JetKernel D.shell.p => B.normalize (H.normalization j))
          ((hRead j).trans (congrArg (sourceRGGaussianStep D g j) ih))).trans (hStep j).symm
      exact hP.trans ((congrArg (fun B : JetKernel D.shell.p => L.add (B.trim D.shell (j + 1))) hN).trans hS.symm)
  have hH : item4TrialSampledHistory q l z = H := rfl
  have hG : criticalComplexShells D z false = g := physicalItem4_trialShells_eq_production A V
  change sourceRGGaussianStep D (criticalComplexShells D z false) J
    (sourceRGSampledSourceFreeInput D (criticalComplexShells D z false)
      (item4TrialSampledHistory q l z) U J) = _
  rw [hH, hG]
  exact (congrArg (sourceRGGaussianStep D g J) (hRec J).symm).trans (hRead J).symm

/-- A finite trial whose normalized locals match physical production
from its prepared endpoint gives that production's exact full raw
kernel. Compatibility is tested on the independent locals. The
agreement of the causal ratios follows from the shared quartics. -/
theorem physicalItem4_trialAtCompatiblePreparedSolution
    (A : AdaptedInfraredCutoffData) (V₀ : JetKernel A.shell.p) (J : ℕ)
    (t : ℂ) (x : Item4Trial J) :
    let l := physicalT2ExtendPrefix (item4TrialQuartic t x)
    let z := item4TrialRatios A t x
    let V := item4TrialTaylorEndpoint A V₀ (item4TrialQuadratic x 0) t
    let H := PhysicalT2BulkHistory.prescription A V
    (∀ k ≤ J, (item4TrialQuadratic x k).1 = (H.localCoefficients k).nu ∧
      (item4TrialQuadratic x k).2 = (H.localCoefficients k).slope ∧ l k = (H.localCoefficients k).quartic) →
    item4TrialSampledRaw A V₀ (item4TrialQuadratic x) l z J = PhysicalT2BulkHistory.raw A V J := by
  intro l z V H hMatch
  let q' k : Item4TrialQuadratic := ((H.localCoefficients k).nu, (H.localCoefficients k).slope)
  let l' k := (H.localCoefficients k).quartic
  let z' k := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  have hL (k : Fin (J + 1)) :
      item4TrialQuartic t x k = ((PhysicalT2BulkHistory.state A V k.val).1 (Fin.last k.val)).1.2.2 := by
    have h := (hMatch k.val (Nat.le_of_lt_succ k.isLt)).2.2
    dsimp only [l] at h
    rw [physicalT2ExtendPrefix, dite_eq_left (Nat.le_of_lt_succ k.isLt), Fin.eta] at h
    cases k using Fin.cases with
    | zero => exact h
    | succ k => exact h
  have hZ (k : ℕ) (hk : k ≤ J) : z k = z' k :=
    physicalItem4_trialRatios_eq_production_of_quartics A V t x hL k (hk.trans (Nat.le_succ J))
  have hQ (k : ℕ) (hk : k ≤ J) : item4TrialQuadratic x k = q' k :=
    Prod.ext (hMatch k hk).1 (hMatch k hk).2.1
  have hRaw := item4TrialSampledRaw_congr_prefix A V₀ J hQ (fun k hk => (hMatch k hk).2.2) hZ
  rw [hRaw]
  apply physicalItem4_sampledRaw_eq_production_of_preparedInitial
  have ht : l 0 = t := by simp [l, physicalT2ExtendPrefix, item4TrialQuartic]
  change item4TrialTaylorEndpoint A V₀ (item4TrialQuadratic x 0) t =
    item4TrialTaylorEndpoint A V₀ (q' 0) (l' 0)
  have ht' : t = l' 0 := ht.symm.trans (hMatch 0 (Nat.zero_le _)).2.2
  exact congrArg₂ (item4TrialTaylorEndpoint A V₀) (hQ 0 (Nat.zero_le _)) ht'

end TiltedIsing.Impl.RG.Packet3
