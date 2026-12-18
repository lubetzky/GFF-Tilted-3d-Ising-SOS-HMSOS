-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedRenewal
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedMeshLimits
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected

/-! # Construction through the joint stop from the first receiving state -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The first joint receiving state extends to the last depth of the
window. The unsigned prices are chosen before that depth, and the
result returns the signed auxiliary states on the grouped plane run. -/
theorem selectedStagedStoppedConstruction_of_first_and_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κPlane > (0 : ℝ), ∀ (ρmin ηmax : ℝ), 0 < ηmax →
    ∃ κWork ηSpatial : ℝ, ∃ T : ℝ≥0∞, 0 < κWork ∧ 0 < ηSpatial ∧ ηSpatial ≤ ηmax ∧ T < ⊤ ∧
      ∀ κ κ' : ℝ, 0 < κ → κ ≤ κWork → κ+ηSpatial ≤ κ' → κ' ≤ κPlane → ∃ ρ₀ a : ℝ, 0 < ρ₀ ∧ 0 < a ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ ρplus e eK : ℝ, ∃ CK : ℝ≥0∞, ∃ CF : ℝ,
        2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus ∧ ρmin ≤ ρplus ∧
        0 < e ∧ 0 < eK ∧ CK < ⊤ ∧ 0 ≤ CF ∧
      ∀ (A F Cflat rFlat : ℝ), 0 ≤ A → 0 ≤ F → 0 ≤ Cflat → 0 < rFlat →
      ∃ ε η d K : ℝ, 0 < ε ∧ ε < rFlat ∧ 0 < η ∧ 0 < d ∧ 0 ≤ K ∧ A ≤ K ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L)
        (M : ℕ) (m Aplane : ℝ) (δ : ℝ≥0∞)
        (v₀ : ∀ p : SectorWord 0, VM p.1 0) (u₀ : ℝ → ∀ p : SectorWord 0, VM p.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let cap := ENNReal.ofReal (m/2)
        let x := ENNReal.ofReal (Aplane*|g|)
        let t := 2*(cap+cap)+x
        let σ := (2 : ℝ)^(-(3/4 : ℝ))
        let mass := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
          (fun p => selectedPlaneDirections ∘ p.2.1)
        let seedRead (p : SelectedScalarInputWord) :=
          nativePositionContactAmplitude
            (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
              (nativePositionSourceDegree_le 0))
            nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v₀ ⟨p.1.val,p.2,Fin.elim0⟩)
            (.inr nativePositionLocalQuarticColors)
        let q₀ := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * (∑' p, seedRead p)
        let p₀ := stagedOrdinaryPrescribedSeed w.D q₀
        1 < jointStop w → 1 ≤ L → 0 < m → m ≤ e → |g| < d →
        x ≤ ENNReal.ofReal a → t ≤ ENNReal.ofReal eK → T*(6*t) ≤ 1/2 → δ < ⊤ →
        CK*x ≤ ENNReal.ofReal (min η (1/201)) → CF*δ.toReal ≤ F*|g| *σ →
        ENNReal.ofReal (ρ^4/s.val^2 * (K*|g|)) ≤ (1-ENNReal.ofReal σ)*x →
        ENNReal.ofReal (ρplus^4/s.val^2 * (K*|g|)) < cap →
        ‖q₀‖ ≤ A*|g| → ‖z 0‖ ≤ F*|g| →
        (∀ (k : ℕ) (a : ℂ), ‖a‖ < rFlat → ‖coefficientRgComplexReferencePrefixBeta w.D k (fun _ => a)‖ ≤
          Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^k) →
        FiniteWindowCompensatedPlaneSeedFibres w g v₀ → (∀ p, p.1 = 0 → v₀ p = 0) →
        mass v₀ ≤ x → mass p₀ ≤ x → planeRhoFloor support ≤ ρ →
        (∃ q v p u, StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ 1 q v p u ∧
          q 0 = q₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ u 0 = u₀ ∧ ∀ j ≤ 1, ‖q j‖ ≤ K*|g| ) →
        ∃ (v : ℕ → ∀ l : SectorWord 0, VM l.1 0) (u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0),
          StagedOrdinaryGroupedPlaneBudget w g κ' ρ Aplane K v ∧
          v 0 = v₀ ∧ u 0 = u₀ ∧
          ∀ j, 0 < j → j < jointStop w →
            StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t (u j) (v j) ∧
            ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0 := by
  obtain ⟨κPlane,hκPlane,H⟩ := selectedStagedJointPrefix_succ_of_flatBeta_and_prices P
  refine ⟨κPlane,hκPlane,?_⟩
  intro ρmin ηmax hηmax
  obtain ⟨κWork,ηS,T,hκWork,hηS,hηSmax,hT,H⟩ := H ρmin ηmax hηmax
  refine ⟨κWork,ηS,T,hκWork,hηS,hηSmax,hT,?_⟩
  intro κ κ' hκ hκWork' hκκ' hκ'
  obtain ⟨ρ₀,a,hρ₀,ha,H⟩ := H κ κ' hκ hκWork' hκκ' hκ'
  refine ⟨ρ₀,a,hρ₀,ha,?_⟩
  intro ρ hρ
  obtain ⟨ρplus,e,eK,CK,CF,hρplus,hFloor,he,heK,hCK,hCF,H⟩ := H ρ hρ
  refine ⟨ρplus,e,eK,CK,CF,hρplus,hFloor,he,heK,hCK,hCF,?_⟩
  intro A F Cflat rFlat hA hF hFlat hrFlat
  obtain ⟨ε,η,d,K,hε,hεFlat,hη,hd,hK,hAK,H⟩ := H A F Cflat rFlat hA hF hFlat hrFlat
  refine ⟨ε,η,d,K,hε,hεFlat,hη,hd,hK,hAK,?_⟩
  intro i g L hL M m Aplane δ v₀ u₀ w z cap x t σ mass seedRead q₀ p₀ hStop hLlarge hm hme hg
    hx ht hSmall hδ hRatioPrice hForcingPrice hPlane hAux hq₀ hz₀ hFlatPrice hSeed hZero hMassV hMassP
    hRhoFloor hFirst
  have hσ : 0 ≤ σ := Real.rpow_nonneg (by norm_num) _
  have hForcing (J : ℕ) (hJ : 0 < J) :
      CF*(δ * ENNReal.ofReal σ^(J-1)).toReal ≤ F*|g| *σ^J := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hσ, ← mul_assoc]
    calc
      _ ≤ (F*|g| *σ)*σ^(J-1) := mul_le_mul_of_nonneg_right hForcingPrice (pow_nonneg hσ _)
      _ = F*|g| *σ^((J-1)+1) := by rw [pow_succ]; ring
      _ = F*|g| *σ^J := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hJ)]
  have hComplete := stagedOrdinaryJointPrefix_throughStop_of_first_and_renewal q₀ v₀ p₀ u₀ hStop hFirst
  have hRenew (J : ℕ) (q : ℕ → ℂ) (v p : ℕ → ∀ l : SectorWord 0, VM l.1 0)
      (u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0)
      (hJ : 0 < J) (hJS : J+1 < jointStop w)
      (hSeedQ : q 0 = q₀)
      (hPrefix : StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ J q v p u) := by
    exact H i g L hL M J m x δ q v p u hJ hJS hLlarge hm hme hg hx ht hSmall hδ
      hRatioPrice (hForcing J hJ) hPlane hAux (by rwa [hSeedQ]) hz₀
      (fun k hk => hFlatPrice k (q k) (((hPrefix.guards k hk).1).trans_lt hεFlat)) hPrefix
  obtain ⟨q,v,p,u,hPrefix,hq,hv,hp,hu,hBound⟩ := hComplete (fun J q v p u hJ hJS hq hPrefix => by
    obtain ⟨q',v',p',u',hP,he,hB,_⟩ := hRenew J q v p u hJ hJS hq hPrefix
    exact ⟨q',v',p',u',hP,he,hB⟩)
  have hκpos := hκ.trans_le ((le_add_of_nonneg_right hηS.le).trans hκκ')
  have hρpos := hρ₀.trans_le hρ
  have hData : StagedOrdinaryPurePlaneData w.D q z 0 (p 0) := by
    rw [hp]
    have hqP : p₀ = stagedOrdinaryPrescribedSeed w.D (q 0) := by rw [hq]
    rw [hqP]
    exact stagedOrdinaryPrescribedSeed_pureData w.D q z κ' ρ hκpos.le hρpos
      (planeSlotConst_selected_sq_le P i hRhoFloor) (hqP ▸ (hMassP.trans_lt ENNReal.ofReal_lt_top))
  have hZeroP (l : SectorWord 0) (hl : l.1 = 0) : p 0 l = 0 := by
    rw [hp]
    simp [p₀,stagedOrdinaryPrescribedSeed,hl]
  obtain ⟨hSum,_⟩ := finiteWindowStagedSeedQuartic_summable_and_enorm_le P i κ' ρ hκpos hρpos
    v₀ x ENNReal.ofReal_lt_top hMassV
  have hCharge := finiteWindowCompensatedPlaneSeedFibres_neutral w g v₀ hSeed
  obtain ⟨hBudget,hAuxStates⟩ := hPrefix.to_groupedPlaneBudget_and_auxiliaryStates hBound
    (hv.symm ▸ hZero) hZeroP (hv.symm ▸ hMassV) (hp.symm ▸ hMassP)
    (by rw [hp,hq]) hData (hv.symm ▸ hCharge)
    (by simpa only [hv] using hSum) (by rw [hv,hq])
  refine ⟨v,u,hBudget,hv,hu,fun j hj hs => ⟨hAuxStates j hj hs,?_⟩⟩
  exact (hPrefix.rows j hj (by omega)).reservedRows.mono fun _ ⟨_,_,hz⟩ => hz

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
