-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedJointFirst
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedFirstPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedFirstPlaneOnSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedForcing
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected

/-! # Initialization of the stopped prefix on the actual compensated seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The selected compensated seed supplies the first complete prefix,
including its signed auxiliary rows and the seed forcing pair. -/
theorem selectedStagedInitialPrefix_of_compensatedSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    :
    ∃ κPlane > (0 : ℝ), ∀ ηmax : ℝ, 0 < ηmax →
    ∃ κWork ηSpatial ε₀ ρ₀ ρmin : ℝ, ∃ T : ℝ≥0∞, 0 < κWork ∧
      0 < ηSpatial ∧ ηSpatial ≤ ηmax ∧ 0 < ε₀ ∧ 0 < ρ₀ ∧ 0 < ρmin ∧ T < ⊤ ∧
      ∀ κ κ' ρ ρplus Aseed η : ℝ, 0 < κ → κ ≤ κWork → κ+ηSpatial ≤ κ' → κ' ≤ κPlane →
        ρ₀ ≤ ρ → ρmin ≤ ρplus → 2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus →
        ρ ≤ ρplus → 0 ≤ Aseed → 0 < η →
      ∃ C Caux F₀ d : ℝ, 0 ≤ C ∧ 0 < Caux ∧ 0 ≤ F₀ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ (v₀ : ∀ p : SectorWord 0, VM p.1 0) (cap x δ : ℝ≥0∞) (ε F K : ℝ),
          let mass := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
            (fun p => selectedPlaneDirections ∘ p.2.1)
          let read (p : SelectedScalarInputWord) :=
            nativePositionContactAmplitude
              (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
                (nativePositionSourceDegree_le 0))
              nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v₀ ⟨p.1.val,p.2,Fin.elim0⟩)
              (.inr nativePositionLocalQuarticColors)
          let q₀ := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2*(∑' p, read p)
          let p₀ := stagedOrdinaryPrescribedSeed w.D q₀
          ENNReal.ofReal (Caux*|g|) ≤ cap → cap < ⊤ →
          ENNReal.ofReal (24*Aseed*|g|) ≤ x → ENNReal.ofReal (C*|g|) ≤ x →
          x ≤ 1 → ENNReal.ofReal (C*|g|) ≤ δ → T*(6*(2*(cap+cap)+x)) ≤ 1/2 →
          C*|g| ≤ ε → ε ≤ ε₀ → F₀ ≤ F → C ≤ K →
          FiniteWindowCompensatedPlaneSeedFibres w g v₀ → (∀ p, p.1 = 0 → v₀ p = 0) →
          mass v₀ ≤ ENNReal.ofReal (Aseed*|g|) →
          mass p₀ ≤ x ∧ ‖q₀‖ ≤ C*|g| ∧
          ∃ q v pure u, StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ 1 q v pure u ∧
            q 0 = q₀ ∧ v 0 = v₀ ∧ pure 0 = p₀ ∧ (∀ j ≤ 1, ‖q j‖ ≤ K*|g| ) := by
  obtain ⟨κJ,hκJ,HJ⟩ := selectedStagedJointRows_first_of_groupedSteps P D₀
  obtain ⟨κP,ρP,hκP,hρP,HP⟩ := selectedStagedFirstPlaneTables_of_compensatedSeed P D₀
  obtain ⟨ΓF,κF,εF,TF,hΓF,hκF,hεF,hTF,HF⟩ := selectedStagedQuartic_seedForcing_of_groupedMass P
  let κ₀ := min κJ (min κP κF)
  refine ⟨κ₀,lt_min hκJ (lt_min hκP hκF),?_⟩
  intro ηmax hηmax
  obtain ⟨ΓJ,κWork,εJ,ηS,ρmin,TJ,hΓJ,hκWork,hεJ,hηS,hηSmax,hρmin,hTJ,HJ⟩ := HJ ηmax hηmax
  let ε₀ := min εJ εF
  let ρ₀ := max ρP (max (4*planeRhoFloor support) (16*Real.sqrt (max ΓJ ΓF)))
  let T := max TJ TF
  refine ⟨κWork,ηS,ε₀,ρ₀,ρmin,T,hκWork,hηS,hηSmax,lt_min hεJ hεF,
    (zero_lt_one.trans_le hρP).trans_le (le_max_left ..),hρmin,max_lt_iff.mpr ⟨hTJ,hTF⟩,?_⟩
  intro κ κ' ρ ρplus Aseed η hκ hκWork' hκκ' hκ' hρ hρmin' hReserve hρplus hAseed hη
  have hκlt := (lt_add_of_pos_right κ hηS).trans_le hκκ'
  have hκpos := hκ.trans hκlt
  have hρpos := (zero_lt_one.trans_le hρP).trans_le ((le_max_left ..).trans hρ)
  have hρFloor : 4*planeRhoFloor support ≤ ρ := (le_max_left ..).trans ((le_max_right ..).trans hρ)
  have hWeight (G : ℝ) (hG : G ≤ max ΓJ ΓF) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans
      ((le_max_right ..).trans ((le_max_right ..).trans hρ))
  obtain ⟨Caux,dJ,hCaux,hdJ,HJ⟩ := HJ κ κ' ρ ρplus hκ hκWork' hκκ' (hκ'.trans (min_le_left ..))
    hρFloor (hWeight ΓJ (le_max_left ..)) hρmin' hReserve hρplus
  obtain ⟨C,dP,hC,hdP,HP⟩ := HP κ κ' ρ Aseed η hκ hκlt
    (hκ'.trans ((min_le_right ..).trans (min_le_left ..))) ((le_max_left ..).trans hρ) hAseed hη
  obtain ⟨CF,hCF,HF⟩ := HF κ' ρ hκpos (hκ'.trans ((min_le_right ..).trans (min_le_right ..)))
    (by linarith [planeRhoFloor_pos support]) (hWeight ΓF (le_max_right ..))
  refine ⟨C,Caux,CF*(24*Aseed),min dJ dP,hC,hCaux,by positivity,lt_min hdJ hdP,?_⟩
  intro i g hg hg'
  filter_upwards [HJ i g hg (hg'.trans_le (min_le_left ..)),HP i g (hg'.trans_le (min_le_right ..))]
    with L hJ hP
  intro hL
  filter_upwards [hJ hL,hP hL] with M HJ HP
  intro w v₀ cap x δ ε F K mass read q₀ p₀ hCap hCapFin hXseed hXC hx hδ hSmall hCε hε hF hK
    hSeed hZero hv₀
  have hxFin := hx.trans_lt ENNReal.one_lt_top
  have hv₀' := hv₀.trans ((ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith : Aseed ≤ 24*Aseed) hg.le)).trans hXseed)
  have hMassP := stagedOrdinaryPrescribedSeed_planeMass_le_of_seedRead w.D κ' ρ hκpos hρpos
    v₀ (ENNReal.ofReal (Aseed*|g|)) ENNReal.ofReal_lt_top hv₀
  have h24 : 24*ENNReal.ofReal (Aseed*|g|) = ENNReal.ofReal (24*Aseed*|g|) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (24 : ℝ)),mul_assoc]
  have hp₀ : mass p₀ ≤ x := (hMassP.trans_eq h24).trans hXseed
  have hR : stagedScale 0 = 1 := by simp [stagedScale]
  obtain ⟨hz₀,hz₁,hSummable,hSumSeed,hQ₀,hQ₁,hLimit,hAtom,v',p',hv,hp,hZero',hMassV,hMassP',hDiff,hRelevant⟩ :=
    HP v₀ hSeed hZero (by simpa only [hR] using hv₀)
  let z := zAt w g
  let atom (l : NativePositionLocalLabel 0) :=
    (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (z 0) (1+z 1) 0
      (finiteWindowOrdinaryAsPlaneWords v₀) l p) - finiteWindowKineticContacts (z 1) 0 l
  let q₁ := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * atom (.inr nativePositionLocalQuarticColors)
  let q (j : ℕ) := if j = 0 then q₀ else q₁
  have hZ (j : ℕ) (hj : j ≤ 1) : ‖z j‖ ≤ min η (1/201) := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact hz₀
    · exact hz₁
  have hQ (j : ℕ) (hj : j ≤ 1) : ‖q j‖ ≤ C*|g| := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · simpa only [q,ite_true] using hQ₀
    · simpa only [q,Nat.one_ne_zero,ite_false] using hQ₁
  obtain ⟨u₀,u',hRows,hAux⟩ := HJ cap x q v₀ v' p' hCap hCapFin hxFin
    ((mul_le_mul' (le_max_left ..) le_rfl).trans hSmall)
    ((hQ 0 (by decide)).trans (hCε.trans (hε.trans (min_le_left ..))))
    (fun j hj => (hZ j hj).trans (min_le_right ..)) hSeed hZero
    (by simpa only [hR] using hv₀') (by simpa only [hR,q,ite_true] using hp₀)
    hv (by simpa only [q,ite_true] using hp) (by simpa only [q,Nat.one_ne_zero,ite_false] using hAtom)
    hZero' (hMassV.trans hXC) (hMassP'.trans hXC) hRelevant
  have hPureSeed : StagedOrdinaryPurePlaneData w.D q z 0 p₀ :=
    stagedOrdinaryPrescribedSeed_pureData w.D q z κ' ρ hκpos.le hρpos
      (planeSlotConst_selected_sq_le P i (by linarith [planeRhoFloor_pos support]))
      (by simpa only [q,ite_true] using hp₀.trans_lt hxFin)
  let xs := ENNReal.ofReal (24*Aseed*|g|)
  have htSmall : TF*xs ≤ 1/2 := by
    let t := 2*(cap+cap)+x
    have ht : t ≤ 6*t := (one_mul t).symm.le.trans (mul_le_mul' (by norm_num) le_rfl)
    have hle := hXseed.trans ((show x ≤ t from le_add_self).trans ht)
    exact (mul_le_mul' (le_max_right ..) hle).trans hSmall
  obtain ⟨hFZ,hFQ⟩ := HF i g L hL M q v₀ p₀ xs
    ((hQ 0 (by decide)).trans (hCε.trans (hε.trans (min_le_right ..))))
    (fun j hj => (hZ j hj).trans (min_le_right ..)) (hXseed.trans hx) htSmall
    (hv₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith : Aseed ≤ 24*Aseed) hg.le)))
    (hMassP.trans_eq h24) hPureSeed (by rfl) hLimit
  have hFX : CF*xs.toReal ≤ F*|g| := by
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 24*Aseed*|g| ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF hg.le
  let v (j : ℕ) := if j = 0 then v₀ else v'
  let p (j : ℕ) := if j = 0 then p₀ else p'
  let u (j : ℕ) := if j = 0 then u₀ else u'
  have hRows' : StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus 1 cap x q (v 1) (p 1) (u 1) := by
    simpa only [v,p,u,Nat.one_ne_zero,ite_false] using hRows
  have hEdge : StagedOrdinaryJointEdgeAt w g 0 (q 1) (v 0) (p 0) (v 1) (p 1) (u 0) (u 1) := by
    simp only [q,v,p,u,ite_true,Nat.one_ne_zero,ite_false]
    exact ⟨hSummable,rfl,hv,hp,hAux.mono fun _ ⟨hB,_,hS,hV⟩ => ⟨hB,hS,hV⟩⟩
  refine ⟨hp₀,hQ₀,q,v,p,u,StagedOrdinaryJointPrefixAt.first_of_rows_and_seedEdge hRows' hEdge
    (fun j hj => ⟨(hQ j hj).trans hCε,hZ j hj⟩) ?_ ⟨hFZ.trans hFX,hFQ.trans hFX⟩,
    by simp [q],by simp [v],by simp [p],?_⟩
  · simpa only [v,p,Nat.one_ne_zero,ite_false] using hDiff.trans hδ
  · exact fun j hj => (hQ j hj).trans (mul_le_mul_of_nonneg_right hK hg.le)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
