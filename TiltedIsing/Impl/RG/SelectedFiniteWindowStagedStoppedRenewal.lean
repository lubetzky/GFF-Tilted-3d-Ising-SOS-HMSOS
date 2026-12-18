-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedJointPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticRenewal
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSignedEndpoint
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureAtomMass

/-! # The causal renewal of a stopped ordinary prefix -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- On a stopped prefix the kinetic limit fixes the next ratio before
the quartic bootstrap prices the restored atom. With that price both
plane tables and the actual auxiliary rows extend by one shell. -/
theorem selectedStagedJointPrefix_succ_of_flatBeta_and_prices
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
        (M J : ℕ) (m : ℝ) (x δ : ℝ≥0∞) (q : ℕ → ℂ)
        (v pure : ℕ → ∀ p : SectorWord 0, VM p.1 0) (u : ℕ → ℝ → ∀ p : SectorWord 0, VM p.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let cap := ENNReal.ofReal (m/2)
        let t := 2*(cap+cap)+x
        let σ := (2 : ℝ)^(-(3/4 : ℝ))
        0 < J → J+1 < jointStop w → 1 ≤ L → 0 < m → m ≤ e → |g| < d →
        x ≤ ENNReal.ofReal a → t ≤ ENNReal.ofReal eK → T*(6*t) ≤ 1/2 → δ < ⊤ →
        CK*x ≤ ENNReal.ofReal (min η (1/201)) →
        CF*(δ * ENNReal.ofReal σ^(J-1)).toReal ≤ F*|g| *σ^J →
        ENNReal.ofReal (ρ^4/s.val^2 * (K*|g|)) ≤ (1-ENNReal.ofReal σ)*x →
        ENNReal.ofReal (ρplus^4/s.val^2 * (K*|g|)) < cap →
        ‖q 0‖ ≤ A*|g| → ‖z 0‖ ≤ F*|g| →
        (∀ k ≤ J, ‖coefficientRgComplexReferencePrefixBeta w.D k (fun _ => q k)‖ ≤
          Cflat*‖q k‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^k) →
        StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ J q v pure u →
        ∃ q' v' pure' u',
          StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ (J+1) q' v' pure' u' ∧
          (∀ k ≤ J, q' k = q k ∧ v' k = v k ∧ pure' k = pure k ∧ u' k = u k) ∧
          ‖q' (J+1)‖ ≤ K*|g| ∧ P267Step w g J := by
  obtain ⟨ΓK,κK,TK,hΓK,hκK,hTK,HK⟩ := selectedStagedSignedEndpoint_of_auxiliaryState P
  obtain ⟨ΓF,κF,TF,hΓF,hκF,hTF,HF⟩ := selectedStagedQuartic_cap_succ_of_groupedPrefix_and_flatBeta P
  obtain ⟨κJ,hκJ,HJ⟩ := selectedStagedJointRows_succ_of_atomPrices P
  let κ₀ := min κJ (min κK κF)
  refine ⟨κ₀,lt_min hκJ (lt_min hκK hκF),?_⟩
  intro ρmin ηmax hηmax
  obtain ⟨κWork,ηSpatial,εJ,TJ,hκWork,hηS,hηSmax,hεJ,hTJ,HJ⟩ := HJ ρmin ηmax hηmax
  let T := max TJ (max TK TF)
  refine ⟨κWork,ηSpatial,T,hκWork,hηS,hηSmax,max_lt_iff.mpr ⟨hTJ,max_lt_iff.mpr ⟨hTK,hTF⟩⟩,?_⟩
  intro κ κ' hκ hκWork' hReserve hκ₀
  have hκlt : κ < κ' := (lt_add_of_pos_right κ hηS).trans_le hReserve
  obtain ⟨ρJ,aJ,hρJ,haJ,HJ⟩ := HJ κ κ' hκ hκWork' hReserve (hκ₀.trans (min_le_left ..))
  let ρ₀ := max ρJ (max (2*planeRhoFloor support) (max (16*Real.sqrt ΓK) (16*Real.sqrt ΓF)))
  let a := min aJ 1
  refine ⟨ρ₀,a,hρJ.trans_le (le_max_left ..),lt_min haJ one_pos,?_⟩
  intro ρ hρ
  have hρpos := hρJ.trans_le ((le_max_left ..).trans hρ)
  obtain ⟨ρplus,e,hρplus,hFloor,he,HJ⟩ := HJ ρ ((le_max_left ..).trans hρ)
  obtain ⟨eK,heK,CK,hCK,HK⟩ := HK κ ρ hκ (hκlt.trans_le
    (hκ₀.trans ((min_le_right ..).trans (min_le_left ..))))
    ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hρ)))
  obtain ⟨CF,hCF,HF⟩ := HF κ' ρ (hκ.trans hκlt) (hκ₀.trans ((min_le_right ..).trans (min_le_right ..)))
    ((le_max_left ..).trans ((le_max_right ..).trans hρ))
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hρ)))
  refine ⟨ρplus,e,eK,CK,CF,hρplus,hFloor,he,heK,hCK,hCF,?_⟩
  intro A F Cflat rFlat hA hF hFlat hrFlat
  obtain ⟨εF,η,dF,K₁,hεF,hεFlat,hη,hdF,hK₁,HF⟩ := HF A F Cflat rFlat hA hF hFlat hrFlat
  let K := max K₁ A
  have hK : 0 ≤ K := hK₁.trans (le_max_left ..)
  let ε := min εJ εF
  let d := min dF (ε/(1+K))
  have hε : 0 < ε := lt_min hεJ hεF
  refine ⟨ε,η,d,K,hε,(min_le_right ..).trans_lt hεFlat,hη,
    lt_min hdF (div_pos hε (by positivity)),hK,le_max_right ..,?_⟩
  intro i g L hL M J m x δ q v pure u w z cap t σ hJ hStop hLlarge hm hme hg
    hx ht hSmall hδ hRatioPrice hForcePrice hPlanePrice hAuxPrice hq₀ hz₀ hFlatPrice hPrefix
  have hKsmall : K*|g| ≤ ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1+K)).mp (hg.trans_le (min_le_right ..))
    nlinarith only [h, abs_nonneg g]
  have ht6 : t ≤ 6*t := (one_mul t).symm.le.trans (mul_le_mul' (by norm_num) le_rfl)
  have hxt : x ≤ t := le_add_self
  have ht2 : 2*t ≤ 6*t := mul_le_mul' (by norm_num) le_rfl
  have hρplus' : ρ ≤ ρplus := by
    let : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
    have hn : 1 ≤ (Fintype.card SelectedPlaneLeg : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
    exact (by nlinarith [mul_le_mul_of_nonneg_right hn hρpos.le] :
      ρ ≤ 2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ).trans hρplus
  have hRows := hPrefix.rows J hJ le_rfl
  have hzJ := ((hPrefix.guards J le_rfl).2.trans (min_le_right ..)).trans_lt (by norm_num : (1/201 : ℝ) < 1/4)
  obtain ⟨_,hP267,hKinetic,hzNext,_,hKPrice,hSummable,hRawSum,hAtom⟩ :=
    HK i g κ' ρplus L hL M J t x (u J) (v J) hLlarge hκlt
      (hκ₀.trans ((min_le_right ..).trans (min_le_left ..))) hρplus' ht
      ((mul_le_mul' (le_max_left ..) ht2).trans ((mul_le_mul' (le_max_right ..) le_rfl).trans hSmall))
      hxt (hx.trans ((ENNReal.ofReal_le_ofReal (show a ≤ 1 from min_le_right ..)).trans_eq ENNReal.ofReal_one))
      hzJ hRows.auxiliary
      (hRows.reservedRows.mono fun _ ⟨_,_,h⟩ => h) hRows.actualMass
      (fun p hp => (hRows.zero p hp).1) hRows.neutral
  let U := finiteWindowOrdinaryAsPlaneWords (v J)
  let aNext (l : NativePositionLocalLabel 0) :=
    (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (z J) (1+z (J+1)) J U l p) -
      finiteWindowKineticContacts (z (J+1)) 0 l
  let qNext := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * aNext (.inr nativePositionLocalQuarticColors)
  let q' := Function.update q (J+1) qNext
  have hOld (k : ℕ) (hk : k ≤ J) : q' k = q k := Function.update_of_ne (by omega) _ _
  have hRows' := hRows.congr_quartic_prefix (fun k hk => (hOld k hk).symm)
  have hCal (k : ℕ) (hk : k ≤ J) :
      (fun l : Fin (k+1) => q' l) = (fun l : Fin (k+1) => q l) := by
    funext l
    exact hOld l ((Nat.le_of_lt_succ l.isLt).trans hk)
  have hz' : ‖z (J+1)‖ ≤ min η (1/201) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (le_min hη.le (by norm_num)),ofReal_norm]
    exact hKPrice.trans hRatioPrice
  have hFullZ (k : ℕ) (hk : k ≤ J+1) : ‖z k‖ ≤ 1/201 := by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact (hPrefix.guards k (Nat.le_of_lt_succ hk)).2.trans (min_le_right ..)
    · exact hzNext
  have hFSmall := (mul_le_mul' (le_max_right ..) (hxt.trans ht6)).trans
    ((mul_le_mul' (le_max_right ..) le_rfl).trans hSmall)
  have hPast (k : ℕ) (hk : k < J) :
      ‖z (k+1) - criticalComplexPrefixScalar w.D k (fun l => q' l, fun l => z l)‖ ≤ F*|g| *σ^k ∧
      ‖(q' (k+1) - q' k) - coefficientRgPrescribedReferencePrefixBeta w.D k
        (fun l => q' l, fun l => z l)‖ ≤ F*|g| *σ^k := by
    rw [hCal k hk.le,hOld k hk.le,hOld (k+1) (Nat.succ_le_of_lt hk)]
    exact hPrefix.forcing k hk
  obtain ⟨hQ,hForcingZ,hForcingQ⟩ := HF i g L hL M J q' (v J) (pure J) x
    (δ * ENNReal.ofReal σ^(J-1)) (hg.trans_le (min_le_left ..))
    (by rwa [hOld 0 (Nat.zero_le _)]) hz₀
    (fun k hk => by rw [hOld k hk]; exact ⟨(hPrefix.guards k hk).1.trans (min_le_right ..),
      (hPrefix.guards k hk).2.trans (min_le_left ..)⟩)
    hFullZ hPast (fun k hk => by simpa only [hOld k hk] using hFlatPrice k hk)
    (hx.trans_lt ENNReal.ofReal_lt_top) hFSmall (ENNReal.mul_lt_top hδ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    hRows.actualMass hRows.pureMass (hPrefix.difference J hJ le_rfl) hForcePrice
    (fun p hp => (hRows.relevant p hp).2) hRows'.pureData (hRawSum _) (hRawSum _)
    (Function.update_self ..) hKinetic
  rw [show q' (J+1) = qNext from Function.update_self ..] at hQ hForcingQ
  replace hQ : ‖qNext‖ ≤ K*|g| := hQ.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg g))
  have hAtomP := selectedStagedPrescribedQuartic_price P i qNext κ' ρ (stagedScale J/2)
    (half_pos (stagedScale_pos J))
  have hAtomA := selectedStagedPrescribedQuartic_price P i qNext κ' ρplus (stagedScale J/2)
    (half_pos (stagedScale_pos J))
  have hAP := hAtomP.2.trans ((ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ ρ^4/s.val^2))).trans hPlanePrice)
  have hAA := (hAtomA.1.trans_le hAtomA.2).trans_lt ((ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ ρplus^4/s.val^2))).trans_lt hAuxPrice)
  change aNext = nativePositionPrescribedQuarticContacts w.D qNext 0 at hAtom
  have hAP' : (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (stagedScale J/2)
      (nativePositionLocalWordLabels.directions 0 l)) * ‖aNext l‖ₑ) ≤ (1-ENNReal.ofReal σ)*x := by
    rw [hAtom]
    exact hAP
  have hAA' : nativeJetPlaneFamilyMass (m := 0) (nativePositionLocalWordLabels.degree 0) κ' ρplus
      (stagedScale J/2) (stagedScale J/2) (nativePositionLocalWordLabels.directions 0)
      (fun l => VectorMeasure.dirac 0 (aNext l)) < cap := by
    rw [hAtom]
    exact hAA
  obtain ⟨v',p',u',hNext,hStepV,hStepP,hDiff,hAux⟩ := HJ i g L hL M J m x q' (v J) (pure J) (u J)
    hLlarge hm hme (hx.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))
    ((mul_le_mul' (le_max_left ..) le_rfl).trans hSmall)
    (fun k hk => by rw [hOld k hk]; exact (hPrefix.guards k hk).1.trans (min_le_left ..)) hFullZ
    hRows' (by simpa only [q',Function.update_self] using hAtom)
    hAP' hAA'
  have hEdge : StagedOrdinaryJointEdgeAt w g J qNext (v J) (pure J) v' p' (u J) u' :=
    ⟨hSummable,rfl,hStepV,hStepP,hAux⟩
  refine ⟨q',Function.update v (J+1) v',Function.update pure (J+1) p',Function.update u (J+1) u',
    hPrefix.succ_of_completedShell hJ qNext v' p' u' hNext hEdge (hQ.trans hKsmall) hz' hDiff hForcingZ
      (by rwa [← hOld J le_rfl]),?_,?_,hP267⟩
  · intro k hk
    have hne : k ≠ J+1 := by omega
    exact ⟨hOld k hk,Function.update_of_ne hne ..,Function.update_of_ne hne ..,Function.update_of_ne hne ..⟩
  · simpa only [q',Function.update_self] using hQ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
