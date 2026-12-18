-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.Reference.PositionShellConsistency
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Noncontact comparison of marked shell rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual finite marked carry and Wick rows approach the plane
rows at any fixed depth from an aligned two-sector input. The local
rows on both sides are set to zero here so they can be compared
separately after subtracting the outgoing finite probe. -/
theorem selectedPositionMarkedNoncontactShell_tendsto_of_incomingComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
        (plane : NativePositionPlaneWords labels κ ρ R) (hκ : 0 ≤ κ),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      let V (L : ℝ) := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ plane
      let Δ (L : ℝ) (m : Fin 2) := nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m)
      Tendsto (fun L => ∑ m, Δ L m) atTop (𝓝 0) →
      let contacts : ∀ m, NativePositionLocalLabel m → ℂ := fun _ _ => 0
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T L.val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
        haveI : Fact (0 < (R/2)*T L.val) := ⟨mul_pos (half_pos hR) Fact.out⟩
        let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        nativeJetFamilyMass (out.degree 1) (T L.val) κ ρ (R/2) (R/2) (out.directions 1)
          (nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L.val
            (fun m => (U L.val m).val) contacts 1 -
            nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
              (fun m => (plane m).val) contacts 1))
        (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hLip⟩ :=
    selectedPositionTorusShell_lipschitz_of_planeActivity_and_comparison P
  obtain ⟨θp, Γp, κp, hθp, hΓp, hκp, hFixed⟩ :=
    selectedPositionShellRows_fixedInput_tendsto_of_contacts P
  refine ⟨max θ θp, max Γ Γp, min κ₀ κp, hθ.trans_le (le_max_left _ _),
    le_trans hΓ (le_max_left _ _), lt_min hκ₀ hκp, ?_⟩
  intro i g j D R T hz hζ hin hout κ ρ hκpos hκcap hρ I labels hDirs U plane hκ hOrd V Δ hCmp contacts
  have hρΓ (G : ℝ) (hG : G ≤ max Γ Γp) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hActivity (t : ℝ) (ht : 0 < t) (ht' : t ≤ max θ θp) :
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*t) :=
    hOrd.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  obtain ⟨K, hK⟩ := hLip i g j (packet7InitialRadius_half_pos D) hz hζ hin hout κ ρ hκpos
    (hκcap.trans (min_le_left _ _)) (hρΓ Γ (le_max_left _ _)) labels hDirs U plane hκ
    (hActivity θ hθ (le_max_left _ _)) hCmp
  let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
  have hIndex : Tendsto (Subtype.val : {L : ℝ // 0 < L} → ℝ) l atTop := tendsto_comap
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let Y : NativePositionWords labels := fun m => (plane m).val
  let M := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y 0)
  have hM : M < ⊤ := (plane 0).property
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (le_trans hΓ (le_max_left _ _))))).trans_le hρ
  have hWin (m : Fin 2) (a : I m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y m a).variation) < ⊤ := by
    apply nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρpos hR m Y _ a
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact (plane m).property
  let (m : Fin 2) (a : I m) : IsFiniteMeasure (Y m a).variation := by
    let : Nonempty (Fin (labels.degree m a) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, labels.positive m a⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt (hWin m a)
  let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
  let rows (L : {L : ℝ // 0 < L}) (Y : NativePositionWords labels) :=
    haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
    nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L.val Y contacts
  let mass (L : {L : ℝ // 0 < L}) (U V : NativePositionWords out) :=
    haveI : Fact (0 < (R/2)*T L.val) :=
      ⟨mul_pos (half_pos hR) (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    nativeJetFamilyMass (out.degree 1) (T L.val) κ ρ (R/2) (R/2) (out.directions 1) (U 1 - V 1)
  let raw (L : {L : ℝ // 0 < L}) := rows L (fun m => (U L.val m).val)
  let fixed (L : {L : ℝ // 0 < L}) := rows L Y
  let target := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j Y contacts
  have hTorus : Tendsto (fun L => mass L (raw L) (fixed L)) l (𝓝 0) := by
    as_aux_lemma =>
      have hUpper : Tendsto (fun L : {L : ℝ // 0 < L} => ENNReal.ofReal (K * ∑ m, Δ L.val m))
          l (𝓝 0) := by
        have h := ((hCmp.comp hIndex).const_mul K)
        rw [mul_zero] at h
        simpa only [Function.comp_apply, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hIndex.eventually hK] with L hL
      obtain ⟨hPos, hFinite, hBound⟩ := hL
      let : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
      let : Fact (0 < (R/2)*T L.val) := ⟨mul_pos (half_pos hR) Fact.out⟩
      let W (Z : NativePositionWords labels) := nativePositionShellRowsT_withContacts labels D g j L.val Z
      let e (m : Fin 2) := nativeJetFamilyMass (out.degree m) (T L.val) κ ρ (R/2) (R/2)
        (out.directions m) (W (fun n => (U L.val n).val) m - W Y m)
      change (∀ m, e m < ⊤) at hFinite
      change (∑ m, (e m).toReal) ≤ K * ∑ m, Δ L.val m at hBound
      have he := (Finset.single_le_sum (f := fun m => (e m).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (1 : Fin 2))).trans hBound
      have he' : e 1 ≤ ENNReal.ofReal (K * ∑ m, Δ L.val m) := by
        rw [← ENNReal.ofReal_toReal (hFinite 1).ne]
        exact ENNReal.ofReal_le_ofReal he
      refine le_trans ?_ he'
      apply ENNReal.tsum_le_tsum
      intro r
      cases r with
      | carry => exact le_rfl
      | wick => exact le_rfl
      | contact r =>
        have h : raw L 1 (.contact r) = fixed L 1 (.contact r) := rfl
        change nativeJetMass (T L.val) κ ρ (R/2) (R/2) (out.directions 1 (.contact r))
          (raw L 1 (.contact r) - fixed L 1 (.contact r)) ≤ _
        rw [h, sub_self]
        simp only [nativeJetMass, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, zero_le]
  have hFixedPlane : Tendsto (fun L => mass L (fixed L) target) l (𝓝 0) := by
    as_aux_lemma =>
      have hDegree := hρΓ Γp (le_max_right _ _)
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let A := (24/25 : ℝ)*ρ
      obtain ⟨hA, hTree, _, hReserve, hDiv⟩ :=
        nativePositionShell_degree_reserves_of_inverse_divisor_guard ρ Γp hΓp hDegree
          (nativeDivisor D g j)⁻¹ (1 : ℂ) hin (by norm_num)
      let E (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ A R R
        (labels.directions m) (fun a => d m^(labels.degree m a/2) • Y m a)
      have hPrice (m : Fin 2) : E m ≤ nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R
          (labels.directions m) (Y m) := by
        apply plane_degreeReserve labels m κ ρ R A hA.le
        fin_cases m
        · change A * Real.sqrt ‖(1 : ℂ)‖ ≤ ρ
          simp only [norm_one, Real.sqrt_one, mul_one]
          dsimp only [A]
          linarith only [hρpos]
        · exact hDiv
      have hSmall : ENNReal.ofReal θp * E 0 ≤ 1/2 := by
        refine (mul_le_mul' le_rfl (hPrice 0)).trans ?_
        change ENNReal.ofReal θp * M ≤ 1/2
        rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul hθp.le,
          ← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
            norm_num]
        apply ENNReal.ofReal_le_ofReal
        have h := (lt_div_iff₀ (show 0 < 4*θp by positivity)).mp
          (hActivity θp hθp (le_max_right _ _))
        nlinarith only [h]
      have h := hFixed i g j hz labels nativePositionLocalWordLabels Y
        (fun _ => contacts) contacts 1 κ ρ A hκpos (hκcap.trans (min_le_right ..))
        hρpos.le hA (by simpa [d] using hin.trans (by norm_num : (17 : ℝ)/16 ≤ 2))
        (by simpa using hReserve.1) hReserve.2 (by simpa using hTree)
        (plane 1).property hDirs hWin ((hPrice 1).trans_lt (plane 1).property)
        ((hPrice 0).trans_lt hM) hSmall (fun _ => tendsto_const_nhds)
      exact h
  have hTotal := hTorus.add hFixedPlane
  rw [add_zero] at hTotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun L => ?_)
  let : Fact (0 < (R/2)*T L.val) :=
    ⟨mul_pos (half_pos hR) (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  exact nativeJetFamilyMass_sub_le (out.degree 1) (T L.val) κ ρ (R/2) (R/2)
    (out.directions 1) (raw L 1) (fixed L 1) (target 1)

end TiltedIsing.Impl.Reference.Packet7R1
