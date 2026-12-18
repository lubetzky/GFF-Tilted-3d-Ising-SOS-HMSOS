-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2FirstAction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Trim
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
import Mathlib.Tactic

/-! # The physical bulk history and its sampled slow action -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT2BulkHistory

open scoped ENNReal

noncomputable section

variable (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)

/-- The recursion starts with the local readout of the corrected endpoint. -/
def state (j : ℕ) : KernelState (physicalKernelChart A false) j :=
  let C := physicalKernelChart A false
  let v := jetFlowLocalEncode (V.localReadout (infraredScale C.shell 0))
  C.referenceGenerated (physicalT2ReferenceScalar A) V v j

/-- The incoming pairing is in the already normalized fields of its own shell. -/
def shells : SourceRGNormalizedShells :=
  fun j => (physicalKernelChart A false).mult j (state A V j).1

/-- Input with the kinetic jet absorbed, before contraction in its own fields. -/
def input (j : ℕ) : JetKernel A.shell.p :=
  let u := state A V j
  (physicalKernelChart A false).input u.1 u.2

/-- Full raw result in the current (Z_j) fields. -/
def raw (j : ℕ) : JetKernel A.shell.p :=
  let u := state A V j
  (physicalKernelChart A false).step u.1 u.2

/-- The output divisor converts the full shell output to the outgoing units. -/
def divisor (j : ℕ) : ℂ := 1 + KernelChart.z (state A V (j+1)).1

/-- The untrimmed ordinary action in outgoing field units. The kinetic
subtraction is implemented when preparing its successor. -/
def normalized : ℕ → JetKernel A.shell.p
  | 0 => V
  | j+1 => (raw A V j).normalize (divisor A V j)

/-- The sampled recursion takes locals already in their own shell's
units, including the residual mass and slope after the single division. -/
def prescription : JetKernelPrescribedHistory where
  localCoefficients
    | 0 => V.localReadout (infraredScale (physicalNativeShellChart A).shell 0)
    | j+1 =>
      let u := state A V (j+1)
      let c := (u.1 (Fin.last (j+1))).1
      let ζ := divisor A V j
      ⟨fun w => c.1 w / ζ, fun w a => c.2.1 w a / ζ, c.2.2⟩
  normalization := divisor A V

/-- The sampled carry and the physical carry use the same outgoing units.
Both sides have the residual local polynomial and the same kernel. -/
theorem input_succ (j : ℕ) :
    let D := physicalNativeShellChart A
    input A V (j+1) =
      (JetKernel.localize D.shell.p (infraredScale D.shell (j+1))
        ((prescription A V).localCoefficients (j+1))).add
        (@JetKernel.trim (jetF54SamplingKernel D) _ (normalized A V (j+1)) D.shell (j+1)) := by
  intro D
  let C : KernelChart := physicalKernelChart A false
  let u : KernelState C j := state A V j
  let u' := C.referenceAdvance (physicalT2ReferenceScalar A) u
  let z := KernelChart.z u'.1
  let B : JetKernel D.shell.p := raw A V j
  let L := B.localReadout (infraredScale D.shell (j+1))
  let CC : JetLocalCoefficients := ⟨fun w => L.nu w / (1+z),
    fun w a => (L.slope w a - z * C.unitJet w a) / (1+z), L.quartic / (1+z)^2⟩
  have hstored : (u'.1 (Fin.last (j+1))).1 = C.readAtRatio (j := j) B z := by
    let z₀ := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
    have hu : u'.1 = Fin.snoc u.1 (C.readAtRatio (j := j) B z₀,z₀) := rfl
    rw [hu, Fin.snoc_last]
    have hz : z = z₀ := KernelChart.referenceAdvance_ratio C _ u
    rw [hz]
  have hloc : (prescription A V).localCoefficients (j+1) = CC := by
    change ⟨fun w => (u'.1 (Fin.last (j+1))).1.1 w / (1+z),
      fun w a => (u'.1 (Fin.last (j+1))).1.2.1 w a / (1+z),
      (u'.1 (Fin.last (j+1))).1.2.2⟩ = CC
    rw [hstored]
    rfl
  have hp := physicalT2_preparedSuccessor A u
  dsimp only at hp
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have ht := physicalT2_trim_normalize B D.shell (j+1) (1+z)
  have hNorm : normalized A V (j+1) = B.normalize (1+z) := rfl
  have hi : input A V (j+1) = C.input u'.1 u'.2 := rfl
  change input A V (j+1) = (JetKernel.localize D.shell.p _ _).add
    ((normalized A V (j+1)).trim D.shell (j+1))
  rw [hi, hloc, hNorm]
  calc
    _ = (JetKernel.localize D.shell.p (infraredScale D.shell (j+1)) CC).add
        ((B.trim D.shell (j+1)).normalize (1+z)) := hp
    _ = _ := congrArg (JetKernel.add (JetKernel.localize D.shell.p
      (infraredScale D.shell (j+1)) CC)) ht.symm

/-- The sampled contraction uses the same signed pairing as the chart step. -/
theorem raw_eq (j : ℕ) :
    raw A V j = sourceRGGaussianStep (physicalNativeShellChart A) (shells A V) j (input A V j) := by
  let D := physicalNativeShellChart A
  let C : KernelChart := physicalKernelChart A false
  let u : KernelState C j := state A V j
  let I : JetKernel D.shell.p := input A V j
  let g := fun k => sourceRGShellPairing D (shells A V k)
  change (jetKernelCanonicalIntegration (fun _ => C.pair u.1)).integration j I =
    (jetKernelCanonicalIntegration g).integration j I
  exact canonicalIntegration_congr_step j (g := fun _ => C.pair u.1) (g' := g) rfl I

private theorem finite_trim_of_input {p : Fin 2 → ℝ × ℝ} (s : ℝ) (hs : 0 ≤ s)
    (a : JetLocalCoefficients) (R : JetKernel p) {κ ρ : ℝ}
    (h : ((JetKernel.localize p s a).add R).FiniteAt κ ρ s) : R.FiniteAt κ ρ s := by
  let L := JetKernel.localize p s a
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have he : (L.add R).add (L.smul (-1)) = R := by
    apply JetKernel.ext_value
    funext n b x
    simp only [JetKernel.add, JetKernel.smul]
    ring
  rw [← he]
  exact h.add (hL.smul (-1)) hs

/-- The actual untrimmed outputs match on the adapted slow quotient
through the prescribed depth. The explicit numerical input bounds are
the domain of the normally summable signed contraction. -/
theorem sampledAction_of_norms
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (J : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let N := PhysicalT2BulkHistory.normalized A V
    (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ j < J, SourceRGShellBounds D j κ c₁ cΓ (g j)) →
    (∀ j ≤ J, (N j).FiniteAt κ ρ (infraredScale D.shell j) ∧
      (coefficientRgSampledIntegratedKernel D g H V j).FiniteAt κ ρ (infraredScale D.shell j)) →
    (∀ j < J, ∃ x : ℝ, 0 ≤ x ∧ (c₁/cΓ)*x ≤ 1 ∧
      (PhysicalT2BulkHistory.input A V j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x ∧
      (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ
        (infraredScale D.shell j) ≤ ENNReal.ofReal x) →
    ∀ j ≤ J, Quotient.mk (sourceRGActionSetoid D j) (N j) =
      coefficientRgSampledIntegratedAction D g H V j
    := by
  intro D g H N hreserve hShell hFinite hSmall
  let sampled := coefficientRgSampledIntegratedKernel D g H V
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hi (j : ℕ) (hj : j ≤ J) :
      (N j).LowEquivalent (jetEnlargedSamplingRadius D j) (sampled j) := by
    induction j with
    | zero => exact JetKernel.LowEquivalent.refl _ V
    | succ j ih =>
      have hj' : j < J := Nat.lt_of_succ_le hj
      obtain ⟨x,hx,hxSmall,hI,hF⟩ := hSmall j hj'
      let s := infraredScale D.shell j
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let L := JetKernel.localize D.shell.p s (H.localCoefficients j)
      let K₁ := input A V j
      let K₂ := sourceRGSampledSourceFreeInput D g H V j
      have hK₂ : K₂ = L.add ((sampled j).trim D.shell j) :=
        sourceRGSampledSourceFreeInput_eq_add_trim D g H V j
      have f₁ : K₁.FiniteAt κ ρ s := hI.trans_lt ENNReal.ofReal_lt_top
      have f₂ : K₂.FiniteAt κ ρ s := hF.trans_lt ENNReal.ofReal_lt_top
      have hInput : K₁.LowEquivalent (jetEnlargedSamplingRadius D j) K₂ := by
        cases j with
        | zero =>
          have hu : K₁ = V := physicalT2_firstInput A V
            (jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0)))
          rw [hK₂] at f₂
          have hKey := physicalT2_reconstructInitial D V hκ hρ (hFinite 0 hj'.le).1 f₂
          rw [hu, hK₂]
          exact hKey
        | succ k =>
          have hK₁ : K₁ = L.add ((N (k+1)).trim D.shell (k+1)) := input_succ A V k
          rw [hK₁] at f₁
          rw [hK₂] at f₂
          have h₁ : ((N (k+1)).trim D.shell (k+1)).FiniteAt κ ρ s :=
            finite_trim_of_input s hs.le _ _ f₁
          have h₂ : ((sampled (k+1)).trim D.shell (k+1)).FiniteAt κ ρ s :=
            finite_trim_of_input s hs.le _ _ f₂
          obtain ⟨hN,hS⟩ := hFinite (k+1) hj'.le
          have hEq := sourceRGRemainder_lowEquivalent_sampledTrim D (k+1) hκ hρ hN hS (ih hj'.le)
          have hRefl := sourceRGRemainder_lowEquivalent_sampledTrim D (k+1) hκ hρ hN hN
            (JetKernel.LowEquivalent.refl _ _)
          have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
          rw [hK₁, hK₂]
          exact (JetKernel.LowEquivalent.refl _ L).add_of_finiteAt
            (hRefl.symm.trans hEq) hL hL h₁ h₂ hκ.le hρ hs
      have hn : N (j+1) = (sourceRGGaussianStep D g j K₁).normalize (H.normalization j) :=
        congrArg (fun B : JetKernel D.shell.p => B.normalize (H.normalization j)) (raw_eq A V j)
      have hnext : sampled (j+1) = (sourceRGGaussianStep D g j K₂).normalize (H.normalization j) :=
        coefficientRgSampledIntegratedKernel_succ D g H V j
      rw [hn, hnext]
      exact sourceRGGaussianStep_normalize_lowEquivalent_of_shellBounds D g j hρ (hShell j hj')
        (by simpa only [norm_one, mul_one] using hreserve) _ hInput hx hxSmall hI hF
  intro j hj
  exact physicalT2_action_eq_of_lowEquivalent D j hκ.le hρ (hFinite j hj).1
    (hFinite j hj).2 (hi j hj)

end
end TiltedIsing.Impl.RG.Packet3.PhysicalT2BulkHistory
