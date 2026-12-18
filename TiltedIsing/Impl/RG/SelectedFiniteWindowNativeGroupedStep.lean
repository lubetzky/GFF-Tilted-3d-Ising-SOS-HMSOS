-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedTorusFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # The grouped torus successor on the actual native run -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The grouped table reads the prepared native input on its receiving mask. -/
@[expose] noncomputable def NativeGroupedPreparedReadAt
    (w : Window) (g : ℂ) (j : ℕ) (v : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  let D := w.D
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let X := gmt20NativeShellInput P c w.L (nativeStepRatio D g j)
    (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j w.L)
  let mask := nativeReceivingLowModeProjection c w.L j
  ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k (mask
    (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
      Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord k (mask X))

/-- On the actual native run the grouped successor reads the next prepared
input. The grouping and the division are the ones used by the auxiliary
recursion, including for the uncontracted singleton. -/
theorem selectedNativeGroupedPreparedReadAt_succ_of_weightedPretrim
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L) (j : ℕ) (κ ρ : ℝ), 0 < κ → 0 < ρ →
    ∀ (u : ∀ q : SectorWord 0, VM q.1 0),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,0⟩
      let c := packet7InitialRadius D
      let T := c/2*L
      let R := stagedScale j
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos (stagedScale_pos j)) Fact.out⟩
      let z := nativeStepRatio D g j
      let z' := nativeStepRatio D g (j+1)
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L z
        (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L)
      let K (p : Σ r, FiniteWindowGroupedCutIndex r) := finiteWindowGroupedCut p.2.1 p.2.2
      let d (p : Σ r, FiniteWindowGroupedCutIndex r) :=
        (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
      let ν (p : Σ r, FiniteWindowGroupedCutIndex r) := finiteWindowGroupedOrdinaryCutAt
        (selectedTorusGeometryAtRatio D z j L) (finiteWindowOrdinaryAsPlaneWords u) p.2
      1 ≤ T → 1+z' ≠ 0 → nativeReceivingVacuum D g L j ≠ 0 →
      nativeJetFamilyMass (fun p => (K p).degree) T κ (ρ*Real.sqrt (‖(1+z')⁻¹‖/2)) R R d ν < ⊤ →
      (∀ p : SelectedScalarInputWord, IsFiniteMeasure (u ⟨p.1.val,p.2,Fin.elim0⟩).variation) →
      NativeGroupedPreparedReadAt w g j u → scalarPart (substitute X) = 0 →
      Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute X) r)‖) →
      ∃ v, StagedOrdinaryTorusStepAtRatio D L hL j z z' u v ∧
        nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ (R/2) (R/2)
          (fun q => selectedPlaneDirections ∘ q.2.1) v < ⊤ ∧
        NativeGroupedPreparedReadAt w g (j+1) v := by
  classical
  obtain ⟨δ,hδ,hTr⟩ := selectedNativeTargets_coord_eq_zero_of_nonneutral P
  refine ⟨δ,hδ,?_⟩
  intro i g hg L hL j κ ρ hκ hρ u D w c T R z z' X K d ν hPeriod hζ hVac hPretrim hU hRead hScalar hLog
  have hR : 0 < R := stagedScale_pos j
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let a₀ := ρ * Real.sqrt (‖(1+z')⁻¹‖/2)
  have ha₀ : 0 < a₀ :=
    mul_pos hρ (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have hEven : parityMap _ (splitAlg (substitute X)) = splitAlg (substitute X) := by
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap]
    have h := parityMap_nativeShellExponent (packet7C3Parameters D) c L z
      (parityMap_gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j L)
    change parityMap _ (substitute X) = substitute X at h
    rw [h]
  obtain ⟨_,_,_,hRowsFin,v,hFibre,hMass⟩ :=
    stagedOrdinaryTorusStep_fibres_of_weightedPretrim_atRatio D L hL j z z' κ ρ hκ hρ u hζ hPretrim
  refine ⟨v,hFibre,hMass.trans_lt hRowsFin,?_⟩
  unfold NativeGroupedPreparedReadAt
  dsimp only
  let Q := nativeReceivingLowModeProjection c L (j+1)
  let b := basis (irDim c L)
  let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let X' := gmt20NativeShellInput (packet7C3Parameters D) c L z'
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g (j+1) L)
  let word (p : SelectedScalarInputWord) := finiteWindowTransferWord w (Prod.fst ∘ p.2)
    (selectedPlaneDirections ∘ p.2) Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)
  change ∀ k, HasSum (fun p => b.coord k (Q (word p))) (b.coord k (Q X'))
  intro k
  obtain ⟨m,hm,hQ⟩ := coord_receivingProjection c L (j+1) k
  rcases hm with rfl | rfl
  · have hZero (V : Alg (irDim c L)) : b.coord k (Q V) = 0 := by
      simpa only [Q,b,zero_mul] using hQ V
    simpa only [hZero] using (hasSum_zero : HasSum (fun _ : SelectedScalarInputWord => (0 : ℂ)) 0)
  · have hMask (V : Alg (irDim c L)) : b.coord k (Q V) = b.coord k V := by
      simpa only [Q, b, one_mul] using hQ V
    by_cases hUnsupported : k = ∅ ∨ (¬ ∀ l ∈ k, InPhiBlock l) ∨
        ¬ ∀ x, (∏ l ∈ k, nativeCenteredRetainedTranslation c L T x l) = 1
    · have hXZero : b.coord k X' = 0 := by
        rcases hUnsupported with rfl | hPhi | hNeutral
        · exact scalarPart_gmt20NativeShellInput_succ D g z' L j hVac
        · exact coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi D g z' L j k hPhi
        · by_cases hPhi : ∀ l ∈ k, InPhiBlock l
          · exact (hTr i g hg L hL hPeriod T k hPhi hNeutral).1 (j+1) z'
          · exact coord_gmt20NativeShellInput_succ_eq_zero_of_not_all_phi D g z' L j k hPhi
      have hWordZero (p : SelectedScalarInputWord) : b.coord k (word p) = 0 := by
        let q : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
        haveI : IsFiniteMeasure (v q).variation := isFiniteMeasure_variation_of_nativeJetMass_lt_top
          T κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR) p.1.property.2 _ _
          ((ENNReal.le_tsum q).trans_lt (hMass.trans_lt hRowsFin))
        unfold word
        rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
          finiteWindowTransferWord_zeroTransfer_eq_paired]
        exact nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported c L T a k p.1.property.1
          p.1.property.2 _ _ _ hUnsupported
      simp only [hMask,hXZero,hWordZero]
      exact hasSum_zero
    · push Not at hUnsupported
      obtain ⟨hk,_,hNeutral⟩ := hUnsupported
      exact finiteWindowOrdinarySuccessorRead_of_setwise_atRatio w L hL j z z' X κ ρ a₀
        hκ hρ ha₀ (finiteWindowOrdinaryAsPlaneWords u) hU hRead hScalar hEven hLog
        hPretrim hRowsFin v hFibre hMass k hk hMask hNeutral

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
