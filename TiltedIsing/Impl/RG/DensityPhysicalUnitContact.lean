-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitPrepared
public import TiltedIsing.Impl.RG.DensityPositiveLagLocal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorSingleton
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalProjection
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder

/-! # Zero-lag physical memory and the Item 5 contact -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem sourceLocal_exteriorField (e : CoefficientRgEdge) (γ : Fin 2 → Fin 2 → ℂ) :
    SourceRGRawExteriorField (sourceLocal e γ) := by
  constructor
  · intro n α x π
    by_cases hn : n = 2
    · subst n
      simp only [PhysicalT3Successor.sourceLocal_eq_alternating_sited,
        jetKernelOneStepAlternating_comp]
    · simp only [sourceLocal, liftBilinear, sourceRGRawSector, hn, dite_false, mul_zero]
  · intro n α x hCharge
    by_cases hn : n = 2
    · subst n
      rw [PhysicalT3Successor.sourceLocal_eq_alternating_sited]
      unfold jetKernelOneStepAlternating
      refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun π _ => ?_))
      apply mul_eq_zero.mpr
      right
      apply ite_eq_right
      rintro ⟨hb, hw, _, _⟩
      apply hCharge
      rw [← Equiv.sum_comp π (fun i => jetKernelOneStepColorCharge (α i))]
      change (α (π 0)).1.val % 2 = 0 at hb
      change (α (π 1)).1.val % 2 = 1 at hw
      simp [Fin.sum_univ_two, jetKernelOneStepColorCharge, hb, hw]
    · exact dite_eq_right hn

private theorem sourceLocal_discMass_summable (e : CoefficientRgEdge) (γ : Fin 2 → Fin 2 → ℂ)
    (κ ρ s : ℝ) :
    Summable (fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖sourceLocal e γ i.1 i.2.1 i.2.2‖) := by
  classical
  let f (a : Fin 2 → JetLeg) : HmsosSampledSourceCoefficient := ⟨2, a, fun _ => anchor e⟩
  refine summable_of_ne_finset_zero (s := Finset.univ.image f) ?_
  rintro ⟨n, α, x⟩ hx
  by_cases hn : n = 2
  · subst n
    have hPos : x ≠ (fun _ => anchor e) := fun h =>
      hx (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, by subst x; rfl⟩)
    rw [item5_sourceLocal_eq_zero_of_unsupported e γ α x (fun hp => hPos hp.2),
      norm_zero, mul_zero]
  · simp only [sourceLocal, liftBilinear, sourceRGRawSector, hn, dite_false, norm_zero, mul_zero]

/-- On a shell with the matched pairing, ordinary input and outgoing
normalization, the counted physical zero-lag memory is the Item 5 unit
entry at the origin. The incoming local unit has zero weighted remainder,
and both ordinary inputs have the same adapted action. -/
theorem packet8_physicalMemory_self_eq_unitMatrix_of_ordinaryAction
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow K κ ρ c₁ cΓ M C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hsmallNorm : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdeg : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmallOrd : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace)
    (A : HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (hα : ∀ e, S.α j e = A.branchLocal (e, 0))
    (B : Item5PrimitivePrefix (physicalKernelChart D false))
    (hz : (B.history 0).2 = 0)
    (J : JetKernel D.shell.p) (e : CoefficientRgEdge) (he : anchor e = 0) (a b u v : Fin 2) :
    let unit (i l : Fin 2) : ℂ := if (i, l) = (a, b) then 1 else 0
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    B.paired j = g → B.sourcePrepared j [] = J.value → 1 + B.outgoing j = ζ →
    (sourceRGActionSetoid D j).r J V →
    J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    S.memory j j unit u v = B.unitMatrix j j e (u, v) (a, b) := by
  classical
  intro unit s ζ g V hPair hOrd hOut hAction hJ hJsmall hs hV hVbound hReserve
  let leg : Fin 2 → JetLeg :=
    ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)]
  let U := sourceLocal e unit
  have hU : (B.withUnitSource j e a b).sourcePrepared j [e] = U := by
    simpa only [U, unit, Prod.mk.injEq] using B.withUnitSource_sourcePrepared_birth hz j e a b
  have hOrd' : (B.withUnitSource j e a b).sourcePrepared j [] = J.value :=
    (B.withUnitSource_sourcePrepared_nil j j e a b).trans hOrd
  have hRead : sourceRGRawBilinearReadout U = unit := by
    funext u v
    have h := item5_bilinearSymbol_zero U e u v
    have hLeg : (fun i => ((![jetBlackLabel u, jetWhiteLabel v] : Fin 2 → Fin 4) i,
        JetMultiIndex.zero)) =
        ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)] := by
      funext i
      fin_cases i <;> rfl
    rw [he, hLeg] at h
    simp only [add_zero] at h
    exact h.symm.trans (item5_sourceLocal_read e unit u v)
  have hRow : Summable (U 2 leg) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro x hx
    exact item5_sourceLocal_eq_zero_of_unsupported e unit leg x
      (fun h => hx (Finset.mem_singleton.mpr (h.2.trans (funext fun _ => he))))
  have hCoord (i : SourceRGRawSourceIndex) :
      (0 : SourceRGRawSourceSpace) i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        U (2 * i.1 + 2) i.2.1 i.2.2 := by
    rcases i with ⟨k, α, x⟩
    by_cases hk : k = 0
    · subst k
      by_cases h : (fun i => (α i).2) = (fun _ => JetMultiIndex.zero) ∧ x = (fun _ => anchor e)
      · obtain ⟨hA, hX⟩ := h
        have hOrder : jetWordOrder α = 0 := by
          simp only [jetWordOrder, fun i => congrFun hA i, JetMultiIndex.order, JetMultiIndex.zero]
          simp
        have hx : x = 0 := hX.trans (funext fun _ => he)
        rw [hx]
        simp [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight, hOrder,
          rgIntegerDisplacement]
      · have hZero : U (2 * 0 + 2) α x = 0 :=
          item5_sourceLocal_eq_zero_of_unsupported e unit α x h
        simp only [hZero, mul_zero, lp.coeFn_zero, Pi.zero_apply]
    · have hN : 2 * k + 2 ≠ 2 := by omega
      simp only [U, sourceLocal, liftBilinear, sourceRGRawSector, hN, dite_false,
        mul_zero, lp.coeFn_zero, Pi.zero_apply]
  have hDisc := sourceLocal_discMass_summable e unit κ ρ s
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hSqrt : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := Real.sqrt_le_iff.mpr (by norm_num)
  have hGram : Real.sqrt cΓ / ρ ≤ 1 / 16 :=
    (div_le_iff₀ hρ).mpr (by linarith only [hdeg])
  have hLocalReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    linarith only [hSqrt, hGram]
  have hVsmall := (mul_le_mul_of_nonneg_left hVbound
    (div_nonneg G.line_pos.le G.gram_pos.le)).trans hsmallOrd
  have hRows := sourceRGRawMarkedContraction_bilinearRow_summable_of_discMass
    G hρ hLocalReserve J hJ hJsmall U hDisc u v
  have hProjection := hmsosSampledOneSourceLocalProjection_of_adaptedRepresentative
    O hcausal hnorm hsmallNorm j hρ hdeg hsmallOrd hM H U U 0
    (sourceLocal_exteriorField e unit)
    (fun n hn α x => dite_eq_right (hn 0)) (fun _ _ _ _ _ => rfl) rfl
    hs hV hVbound hReserve hDisc hCoord
    A.selfLocal A.branchLocal (A.self_local_sum 0)
    (by rw [hRead]; exact A.branch_local_sum unit 0)
  have hLocal := congrFun (congrFun hProjection u) v
  rw [SourceFlowBlocks.memory, ite_eq_right (Nat.lt_irrefl j)]
  change S.α j unit u v = _
  rw [hα, B.unitMatrix_eq_markedContraction_readout hz j j e a b u v
    (by simpa only [hU] using hRow) (by simpa only [hPair, hOrd', hU] using hRows)]
  rw [hPair, hOrd', hU, hOut,
    sourceRGRawMarkedContraction_bilinearReadout_eq_of_ordinaryAction_and_reserve
      D _ j H hs hρ hLocalReserve hAction hJ hV hJsmall hVsmall U hDisc u v]
  simpa only [hRead, map_zero, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using hLocal.symm

/-- The contact comparison when the prepared ordinary input is the
matched input itself. -/
theorem packet8_physicalMemory_self_eq_unitMatrix_of_shellInputs
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow K κ ρ c₁ cΓ M C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hsmallNorm : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdeg : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmallOrd : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace)
    (A : HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (hα : ∀ e, S.α j e = A.branchLocal (e, 0))
    (B : Item5PrimitivePrefix (physicalKernelChart D false))
    (hz : (B.history 0).2 = 0)
    (e : CoefficientRgEdge) (he : anchor e = 0) (a b u v : Fin 2) :
    let unit (i l : Fin 2) : ℂ := if (i, l) = (a, b) then 1 else 0
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    B.paired j = g → B.sourcePrepared j [] = V.value → 1 + B.outgoing j = ζ →
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    S.memory j j unit u v = B.unitMatrix j j e (u, v) (a, b) := by
  intro unit s ζ g V hPair hOrd hOut hs hV hVbound hReserve
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hVsmall := (mul_le_mul_of_nonneg_left hVbound
    (div_nonneg G.line_pos.le G.gram_pos.le)).trans hsmallOrd
  exact packet8_physicalMemory_self_eq_unitMatrix_of_ordinaryAction D O hcausal hnorm hsmallNorm j
    hρ hdeg hsmallOrd hM H S A hα B hz V e he a b u v hPair hOrd hOut
    ((sourceRGActionSetoid D j).iseqv.refl V) hV hVsmall hs hV hVbound hReserve

end TiltedIsing.Impl.RG
