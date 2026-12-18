-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2RunningPairing
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Regression
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Ordinary and reference-normalized successor algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51
open scoped ENNReal

/-- The common reference slope and the generated step give the
outgoing local in the old fields and its preparation in the new fields. -/
theorem fieldUnitsAt_of_referenceSlope
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    (hRef :
      let D := physicalNativeShellChart A
      let h := (PhysicalT2BulkHistory.state A V j).1
      let l := physicalT2ExtendPrefix (quarticPrefix h)
      let z := physicalT2ExtendPrefix (ratioPrefix h)
      let B := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
        (.zero D.shell.p) z true j
      ∀ w a, (B.localReadout (infraredScale D.shell (j+1))).slope w a =
        physicalT2ReferenceScalar A j (quarticPrefix h) (ratioPrefix h) *
          (physicalKernelChart A false).unitJet w a) :
    FieldUnitsAt A V j := by
  unfold FieldUnitsAt
  intro C D u u' z z' Z B s l Q lref zref Bref
  have hz : z' = physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1) :=
    KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) u
  refine ⟨physicalTreeData_multiplier A (fun _ : Unit => fun _ _ _ => 0) j u.1,
    hz, ?_, ?_, physicalT2_preparedSuccessor A u, physicalT2_beta A u⟩
  · intro w a
    rw [hz]
    exact hRef w a
  · have hh : u'.1 = Fin.snoc u.1
        (C.readAtRatio (j := j) B (physicalT2ReferenceScalar A j
          (quarticPrefix u.1) (ratioPrefix u.1)),
          physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)) := rfl
    rw [hh, Fin.snoc_last, hz]
    rfl

private theorem finite_trim_from_preparation {p : Fin 2 → ℝ × ℝ} (s : ℝ) (hs : 0 ≤ s)
    (q : JetLocalCoefficients) (R : JetKernel p) {κ ρ : ℝ}
    (h : ((JetKernel.localize p s q).add R).FiniteAt κ ρ s) : R.FiniteAt κ ρ s := by
  let L := JetKernel.localize p s q
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have he : (L.add R).add (L.smul (-1)) = R := by
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.add, JetKernel.smul]
    ring
  rw [← he]
  exact h.add (hL.smul (-1)) hs

/-- The two incoming preparations have the same low form. Contract with
one shared shell, apply the same field divisor, and export the outgoing
quotient. The root estimate supplies both outgoing finiteness facts. -/
theorem actionAt_succ_of_shellBounds
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hsmall : (c₁/cΓ)*x ≤ 1) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let B := PhysicalT2BulkHistory.normalized A V
    let L := coefficientRgSampledIntegratedKernel D g H V
    let s := infraredScale D.shell
    let ζ := H.normalization j
    (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (2 * ‖(1 : ℂ)‖)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    ‖ζ - 1‖ ≤ 1/96 →
    SourceRGShellBounds D j κ c₁ cΓ (g j) →
    (B j).FiniteAt κ ρ (s j) → (L j).FiniteAt κ ρ (s j) →
    (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) ≤ ENNReal.ofReal x →
    (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ (s j) ≤ ENNReal.ofReal x →
    ActionAt A V j → ActionAt A V (j+1) := by
  intro D g H B L s ζ hreserve hComparisonReserve hζ hShell hB hL h₁ h₂ hAction
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  let P := JetKernel.localize D.shell.p (s j) (H.localCoefficients j)
  let K₁ := PhysicalT2BulkHistory.input A V j
  let K₂ := sourceRGSampledSourceFreeInput D g H V j
  have hK₂ : K₂ = P.add ((L j).trim D.shell j) :=
    sourceRGSampledSourceFreeInput_eq_add_trim D g H V j
  have f₁ : K₁.FiniteAt κ ρ (s j) := h₁.trans_lt ENNReal.ofReal_lt_top
  have f₂ : K₂.FiniteAt κ ρ (s j) := h₂.trans_lt ENNReal.ofReal_lt_top
  have hInput : K₁.LowEquivalent (jetEnlargedSamplingRadius D j) K₂ := by
    cases j with
    | zero =>
      have hu : K₁ = V := physicalT2_firstInput A V
        (jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0)))
      rw [hK₂] at f₂
      rw [hu, hK₂]
      exact physicalT2_reconstructInitial D V hκ hρ hB f₂
    | succ k =>
      have hK₁ : K₁ = P.add ((B (k+1)).trim D.shell (k+1)) :=
        PhysicalT2BulkHistory.input_succ A V k
      rw [hK₁] at f₁
      rw [hK₂] at f₂
      have h₁' := finite_trim_from_preparation _ hs.le _ _ f₁
      have h₂' := finite_trim_from_preparation _ hs.le _ _ f₂
      have hEq := sourceRGRemainder_lowEquivalent_sampledTrim D (k+1) hκ hρ hB hL hAction.1
      have hRefl := sourceRGRemainder_lowEquivalent_sampledTrim D (k+1) hκ hρ hB hB
        (JetKernel.LowEquivalent.refl _ _)
      have hP : P.FiniteAt κ ρ (s (k+1)) := JetKernel.localize_finiteAt _ _ _ _ _
      rw [hK₁, hK₂]
      exact (JetKernel.LowEquivalent.refl _ P).add_of_finiteAt
        (hRefl.symm.trans hEq) hP hP h₁' h₂' hκ.le hρ hs
  have hn : B (j+1) = (sourceRGGaussianStep D g j K₁).normalize ζ :=
    congrArg (fun B : JetKernel D.shell.p => B.normalize ζ) (PhysicalT2BulkHistory.raw_eq A V j)
  have hl : L (j+1) = (sourceRGGaussianStep D g j K₂).normalize ζ :=
    coefficientRgSampledIntegratedKernel_succ D g H V j
  have hnorm (K : JetKernel D.shell.p) (hK : K.normAt κ ρ (s j) ≤ ENNReal.ofReal x) :
      ((sourceRGGaussianStep D g j K).normalize ζ).FiniteAt κ ρ (s (j+1)) :=
    (physicalT2_normalizedStep_norm_le D g j K ζ hρ hShell hζ hreserve hx hsmall hK).trans_lt
      ENNReal.ofReal_lt_top
  have he := sourceRGGaussianStep_normalize_lowEquivalent_of_shellBounds D g j hρ hShell
    hComparisonReserve ζ hInput hx hsmall h₁ h₂
  have hEq : (B (j+1)).LowEquivalent (jetEnlargedSamplingRadius D (j+1)) (L (j+1)) := by
    rwa [hn, hl]
  have hBn : (B (j+1)).FiniteAt κ ρ (s (j+1)) := hn.symm ▸ hnorm K₁ h₁
  have hLn : (L (j+1)).FiniteAt κ ρ (s (j+1)) := hl.symm ▸ hnorm K₂ h₂
  exact ⟨hEq, physicalT2_action_eq_of_lowEquivalent D (j+1) hκ.le hρ hBn hLn hEq⟩

/-- Uniform reference symmetry and modulus control on the supplied
prefix. The outgoing ratio guard is obtained from the incoming quartics. -/
theorem fieldUnitsAt_of_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap η ε : ℝ, 0 < cap ∧ 0 < η ∧ η ≤ 1/96 ∧ 0 < ε ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (j : ℕ)
      (V : JetKernel (movingNativeChart (P.O i y)).shell.p),
      let A := movingNativeChart (P.O i y)
      let h := (PhysicalT2BulkHistory.state A V j).1
      (∀ k, ‖(h k).2‖ ≤ η ∧ ‖(h k).1.2.2‖ ≤ ε) →
      FieldUnitsAt A V j ∧ ‖PhysicalT2BulkHistory.divisor A V j - 1‖ ≤ 1/96 := by
  obtain ⟨S₀,η₀,κ,c₁,cΓ,hS₀,hη₀,hκ,hc₁,hcΓ,hShell⟩ :=
    physicalT2_referenceShell_of_member support hsupport
  obtain ⟨S₁,η₁,r₁,K,M,hS₁,hη₁,hη₁',hr₁,hK,hM,hRatio⟩ :=
    physicalT2_referenceMagnitude_of_member support hsupport
  obtain ⟨r₀,hr₀,hRef⟩ := physicalT2_referenceCommonSlope_of_shellBounds hκ hc₁ hcΓ
  let η := min η₀ η₁
  let ε := min (min r₀ r₁) (1/(96*K))
  have hε : 0 < ε := lt_min (lt_min hr₀ hr₁) (by positivity)
  refine ⟨min S₀ S₁,η,ε,lt_min hS₀ hS₁,lt_min hη₀ hη₁,
    (min_le_right _ _).trans hη₁',hε,?_⟩
  intro W s b P hs i y j V A h hIn
  let D := physicalNativeShellChart A
  let l := quarticPrefix h
  let z := ratioPrefix h
  let w := physicalT2ExtendPrefix z
  have hQuartic : ∀ k, ‖l k‖ ≤ ε := fun k => (hIn k).2
  have hη₀' : η ≤ η₀ := min_le_left _ _
  have hη₁'₁ : η ≤ η₁ := min_le_right _ _
  have hFull (t : ℕ) (ht : t ≤ j) :
      SourceRGShellBounds D t κ c₁ cΓ (criticalComplexShells D w true t) := by
    let h' : Hist t := fun k => ((0, 0, 0), w k)
    have hHist (k : Fin (t+1)) : ‖(h' k).2‖ ≤ η₀ := by
      have hk := (Nat.le_of_lt_succ k.isLt).trans ht
      simpa only [h', w, physicalT2ExtendPrefix, dite_eq_left hk, z, ratioPrefix] using
        ((hIn ⟨k,Nat.lt_succ_of_le hk⟩).1.trans hη₀')
    have hs₀ := hShell W s b P (hs.trans (min_le_left _ _)) i y t h' hHist
    have hp (k : ℕ) (hk : k ≤ t) : physicalShellRatio h' k = w k := by
      simp only [physicalShellRatio, dite_eq_left hk, h']
    have heq : (physicalKernelChart A true).mult t h' = criticalComplexShells D w true t := by
      funext ν p
      change criticalComplexShells D (physicalShellRatio h') true t ν p = _
      simp only [criticalComplexShells, hp t le_rfl,
        criticalComplexCumulativeNormalization_congr_prefix (t-1)
          (fun k hk => hp k (hk.trans (Nat.sub_le _ _)))]
    exact heq ▸ hs₀
  refine ⟨fieldUnitsAt_of_referenceSlope A V j (hRef A j l z ε hε.le
    ((min_le_left _ _).trans (min_le_left _ _)) hQuartic
    (fun k => ((hIn k).1.trans hη₁'₁).trans hη₁') hFull),?_⟩
  have hSmall := (hRatio W s b P (hs.trans (min_le_right _ _)) i y).2
    j l z ε hε.le ((min_le_left _ _).trans (min_le_right _ _))
    hQuartic (fun k => (hIn k).1.trans hη₁'₁)
  have hDiv : PhysicalT2BulkHistory.divisor A V j - 1 =
      physicalT2ReferenceScalar A j l z := by
    unfold PhysicalT2BulkHistory.divisor
    rw [add_sub_cancel_left]
    exact KernelChart.referenceAdvance_ratio (physicalKernelChart A false) _ _
  rw [hDiv]
  have hεK := mul_le_mul_of_nonneg_left (min_le_right (min r₀ r₁) (1/(96*K))) hK.le
  exact hSmall.trans (hεK.trans_eq (by field_simp))

/-- The ordinary and ordered bulk dictionary on the supplied member. At
each step, the outgoing finiteness and low form follow from the two
incoming prepared kernel bounds on one choice of caps. -/
theorem bulkDictionary_of_budgets_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κ ρ c₁ cΓ η ε : ℝ, 0 < cap ∧ 0 < κ ∧ 0 < ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < η ∧ η ≤ 1/4 ∧ 0 < ε ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (j : ℕ)
      (V : JetKernel (movingNativeChart (P.O i y)).shell.p) (K : PosWord → Raw),
      let A := movingNativeChart (P.O i y)
      (∀ k ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε k) →
      (∀ k ≤ j+1, SlowQuotientAt A V k) ∧
      (∀ k ≤ j, FieldUnitsAt A V k ∧ ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ 1/96) ∧
      (∀ {T : RGTorusShape} {E : Finset CoefficientRgEdge}
        (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ), k ≤ j →
        PhysicalT2SourceCovariant A.shell.p (sourceInput A V K k) → SourceRows (E := E) G A V K k) := by
  obtain ⟨S₀,η₀,κ,c₁,cΓ,cP,hS₀,hη₀,hκ,hc₁,hcΓ,_,hShell⟩ :=
    physicalT2_runningPairingBudgets_of_supportBound support hsupport
  obtain ⟨S₁,η₁,ε,hS₁,hη₁,hη₁',hε,hUnits⟩ := fieldUnitsAt_of_member support hsupport
  let ρ := 16 * Real.sqrt cΓ + 1
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hGram : 4 * (Real.sqrt cΓ / ρ) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ]
    unfold ρ
    linarith
  have hCmp : (2 * ‖(1 : ℂ)‖)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve (1 : ℂ) (by simp)]
  refine ⟨min S₀ S₁,κ,ρ,c₁,cΓ,min η₀ η₁,ε,lt_min hS₀ hS₁,hκ,hρ,hc₁,hcΓ,
    lt_min hη₀ hη₁, (min_le_right _ _).trans (hη₁'.trans (by norm_num)),hε,?_⟩
  intro W s b P hs i y j V K A hBudget
  have hField (k : ℕ) (hk : k ≤ j) :
      FieldUnitsAt A V k ∧ ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ 1/96 :=
    hUnits W s b P (hs.trans (min_le_right _ _)) i y k V
      (fun t => ⟨((hBudget k hk).1 t).1.trans (min_le_right _ _), ((hBudget k hk).1 t).2⟩)
  have hBounds (k : ℕ) (hk : k ≤ j) :=
    hShell i.val (P.fast i) rfl (P.support_eq i).le (hs.trans (min_le_left _ _)) y
      (P.O i y) (P.chart i y) k (PhysicalT2BulkHistory.state A V k).1
      (fun t => ((hBudget k hk).1 t).1.trans (min_le_left _ _))
  refine ⟨?_, hField, ?_⟩
  · have hAction (k : ℕ) (hk : k ≤ j+1) : ActionAt A V k := by
      induction k with
      | zero => exact ⟨JetKernel.LowEquivalent.refl _ _, rfl⟩
      | succ k ih =>
        have hk' : k ≤ j := Nat.le_of_succ_le_succ hk
        obtain ⟨hLocal,hB,hL,⟨x,hx,hSmall,hIn₁,hIn₂,hOrd⟩,hMarked⟩ := hBudget k hk'
        have hSmall' : c₁/cΓ*x ≤ 1 := by
          rw [mul_assoc] at hSmall
          linarith
        have hζ := (hField k hk').2
        have hReserve : (2 * ‖PhysicalT2BulkHistory.divisor A V k‖)^(-(1/2 : ℝ)) +
            4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
          linarith [jetSharp_normalization_reserve _ hζ]
        exact actionAt_succ_of_shellBounds A V k hκ hρ hx hSmall' hReserve hCmp hζ (hBounds k hk').1
          hB hL hIn₁ hIn₂ (ih (Nat.le_of_succ_le hk))
    exact fun k hk => (hAction k hk).2
  · intro T E G k hk hCov
    obtain ⟨_,_,_,⟨x,_,hSmall,_,_,hOrd⟩, hMarked⟩ := hBudget k hk
    let B := hBounds k hk
    let D := SourceMergerRowBounds.ofRescaled (Classical.choice B.1.1.2) B.2
    exact sourceRows_of_inputSectorMass G A V K k hκ.le hρ hc₁.le hcΓ
      (by linarith only [hGram]) hSmall D hCov (fun typ => hMarked _ typ) hOrd

/-- The ordinary part of the dictionary on the supplied member. At
each step, the outgoing finiteness and low form follow from the two
incoming prepared kernel bounds on one choice of caps. -/
theorem ordinaryDictionary_of_budgets_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κ ρ c₁ cΓ η ε : ℝ, 0 < cap ∧ 0 < κ ∧ 0 < ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < η ∧ 0 < ε ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (j : ℕ)
      (V : JetKernel (movingNativeChart (P.O i y)).shell.p) (K : PosWord → Raw),
      let A := movingNativeChart (P.O i y)
      (∀ k ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε k) →
      (∀ k ≤ j+1, SlowQuotientAt A V k) ∧ (∀ k ≤ j, FieldUnitsAt A V k) := by
  obtain ⟨cap,κ,ρ,c₁,cΓ,η,ε,hcap,hκ,hρ,hc₁,hcΓ,hη,_,hε,h⟩ :=
    bulkDictionary_of_budgets_on_member support hsupport
  refine ⟨cap,κ,ρ,c₁,cΓ,η,ε,hcap,hκ,hρ,hc₁,hcΓ,hη,hε,?_⟩
  intro W s b P hs i y j V K A hBudget
  obtain ⟨hAction,hField,_⟩ := h W s b P hs i y j V K hBudget
  exact ⟨hAction, fun k hk => (hField k hk).1⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
