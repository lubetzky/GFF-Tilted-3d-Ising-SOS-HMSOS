-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverProfileBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverRate
import Mathlib.Tactic

/-! # The selected-member bound for the actual weighted receiver profile -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

theorem uvBlackReceive_entry_le_kernelSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (w : Fin 2) (x : Q[T]) (α : JetLeg) :
    ‖uvFieldNativeSection_receive ix (uvNativeSectionCovariance G O ix)
      (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix)
      ((jetBlackLabel w, JetMultiIndex.zero), x) (α, 0)‖ ≤
      ∑ f : Fin 2, ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
        (uvKernelRes (fun z => -uvSectionReducedKernel
          (sourceFastSetup S.family S.member) O f z)))
        (x : Q[T])‖ := by
  classical
  obtain ⟨hentry, hzero⟩ := uvTorus_blackReceive G S O hR hC ix
  have hpar : (jetBlackLabel w).val % 2 = 0 := by fin_cases w <;> decide
  by_cases hsupp : ∃ f : Fin 2, α = (jetBlackLabel f, JetMultiIndex.zero)
  · rcases hsupp with ⟨f, hf⟩
    have hformula : uvFieldNativeSection_receive ix
        (uvNativeSectionCovariance G O ix)
        (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix)
        ((jetBlackLabel w, JetMultiIndex.zero), x) (α, 0) =
        if w = f then uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O f z))) x else 0 := by
      simpa only [uvFieldNativeSection_receive, hpar, ite_true, hf, sub_zero] using
        hentry w f x 0
    rw [hformula]
    by_cases hwf : w = f
    · subst w
      simp only [ite_true]
      have hnon (g : Fin 2) (_ : g ∈ Finset.univ) :
          0 ≤ ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O g)
            (uvKernelRes (fun z => -uvSectionReducedKernel
              (sourceFastSetup S.family S.member) O g z))) x‖ := norm_nonneg _
      exact Finset.single_le_sum hnon (Finset.mem_univ f)
    · simp only [if_neg hwf, norm_zero]
      exact Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) =>
        norm_nonneg (uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O g)
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O g z))) x)
  · have hzero' : (1 + uvNativeSectionCovariance G O ix *
        (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix).transpose)⁻¹
        (ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x))
        (ix.symm (α, 0)) = 0 :=
      hzero w x (ix.symm (α, 0)) (by
        intro f y heq
        apply hsupp
        have hcoord : (α, (0 : Q[T])) = ((jetBlackLabel f, JetMultiIndex.zero), y) := by
          simpa using congrArg ix heq
        exact ⟨f, congrArg Prod.fst hcoord⟩)
    have hz : uvFieldNativeSection_receive ix
        (uvNativeSectionCovariance G O ix)
        (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix)
        ((jetBlackLabel w, JetMultiIndex.zero), x) (α, 0) = 0 := by
      unfold uvFieldNativeSection_receive
      simp only [hpar, ite_true]
      exact hzero'
    rw [hz]
    simp only [norm_zero]
    change 0 ≤ ∑ f : Fin 2, ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
      (uvKernelRes (fun z => -uvSectionReducedKernel
        (sourceFastSetup S.family S.member) O f z))) x‖
    exact Finset.sum_nonneg fun f _ => norm_nonneg _

theorem uvWhiteReceive_entry_le_coeffConvSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (w : Fin 2) (x : X[T]) (α : JetLeg) :
    ‖uvFieldNativeSection_receive ix (uvNativeSectionCovariance G O ix)
      (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix)
      ((jetWhiteLabel w, JetMultiIndex.zero), torusFirstStepModeQuotientEquiv T x) (α, 0)‖ ≤
      (if x = 0 then 1 else 0) +
      ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient
        (sourceFastSetup S.family S.member) w a‖ *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
          (uvKernelConv
            (uvKernelRes (fun z => -uvSectionReducedKernel
              (sourceFastSetup S.family S.member) O w z))
            (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero)))
          (-(torusFirstStepModeQuotientEquiv T x))‖ := by
  classical
  let e := torusFirstStepModeQuotientEquiv T
  let P := sourceFastSetup S.family S.member
  let C := uvNativeSectionCovariance G O ix
  let J := uvFieldNativeSectionCompensator P ix
  obtain ⟨hentry, hzero⟩ := uvTorus_whiteReceive G S O hR hC ix
  have hpar : (jetWhiteLabel w).val % 2 ≠ 0 := by fin_cases w <;> decide
  by_cases hsupp : ∃ f : Fin 2, ∃ a : Option (Fin 2),
      α = (jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit)
  · rcases hsupp with ⟨f, a, hα⟩
    have hformula : uvFieldNativeSection_receive ix C J
        ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0) =
        (if ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), 0) =
            ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x) then 1 else 0) -
        (if f = w then lastMode_compensatingJetCoefficient P f a *
          uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
            (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
              (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))) (-e x) else 0) := by
      unfold uvFieldNativeSection_receive
      simp only [hpar, ite_false]
      rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
      simpa only [P, C, e, hα, zero_sub] using hentry w f a (e x) 0
    have hdelta : ‖(if ix.symm
        ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), 0) =
          ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x) then (1 : ℂ) else 0)‖ ≤
        (if x = 0 then 1 else 0) := by
      by_cases hx : x = 0
      · subst x
        by_cases hlabel : jetWhiteLabel f = jetWhiteLabel w ∧
            a.elim JetMultiIndex.zero JetMultiIndex.unit = JetMultiIndex.zero
        · simp [hlabel]
        · simp [hlabel]
      · have hne : ix.symm
            ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), 0) ≠
          ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x) := by
          intro heq
          have hcoord := congrArg Prod.snd (congrArg ix heq)
          apply hx
          apply e.injective
          simpa using hcoord.symm
        simp [hx, hne]
    have hconv : ‖(if f = w then lastMode_compensatingJetCoefficient P f a *
          uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
            (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
              (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))) (-e x) else 0)‖ ≤
        ∑ a' : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w a'‖ *
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
            (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
              (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖ := by
      by_cases hfw : f = w
      · subst f
        rw [if_pos rfl, norm_mul]
        exact Finset.single_le_sum
          (fun a' _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a)
      · simp [hfw]
        positivity
    rw [hformula]
    calc
      _ ≤ ‖(if ix.symm
          ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), 0) =
            ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x) then (1 : ℂ) else 0)‖ +
          ‖(if f = w then lastMode_compensatingJetCoefficient P f a *
            uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
              (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
                (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))) (-e x) else 0)‖ :=
        norm_sub_le _ _
      _ ≤ _ := add_le_add hdelta hconv
  · have hzero' : (1 + J.transpose * C)⁻¹ (ix.symm (α, 0))
        (ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x)) =
        if ix.symm (α, 0) = ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x) then 1 else 0 :=
      hzero (ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x))
        (ix.symm (α, 0)) (by
          intro q g a heq
          apply hsupp
          have hcoord : (α, (0 : Q[T])) =
              ((jetWhiteLabel g, a.elim JetMultiIndex.zero JetMultiIndex.unit), q) := by
            simpa using congrArg ix heq
          exact ⟨g, a, congrArg Prod.fst hcoord⟩)
    have heqfalse : ix.symm (α, 0) ≠
        ix.symm ((jetWhiteLabel w, JetMultiIndex.zero), e x) := by
      intro heq
      apply hsupp
      have hcoord : (α, (0 : Q[T])) =
          ((jetWhiteLabel w, JetMultiIndex.zero), e x) := by
        simpa using congrArg ix heq
      exact ⟨w, none, by simpa using congrArg Prod.fst hcoord⟩
    have hz : uvFieldNativeSection_receive ix C J
        ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0) = 0 := by
      unfold uvFieldNativeSection_receive
      dsimp
      rw [if_neg hpar]
      rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
      simpa [heqfalse] using hzero'
    rw [hz]
    have hsum : 0 ≤ ∑ a : Option (Fin 2),
        ‖lastMode_compensatingJetCoefficient P w a‖ *
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
            (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
              (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero)))
            (-(e x))‖ :=
      Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hdelta : 0 ≤ (if x = 0 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    simpa only [norm_zero] using add_nonneg hdelta hsum

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

