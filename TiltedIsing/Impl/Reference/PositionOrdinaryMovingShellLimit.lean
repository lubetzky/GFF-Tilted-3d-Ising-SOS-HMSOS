-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryNonlocalShellLimit
public import TiltedIsing.Impl.Reference.PositionShellGuardedLipschitz
import TiltedIsing.Impl.Reference.PositionContactComparisonLimit
import TiltedIsing.Impl.Reference.PositionPlaneTrack
import Mathlib.Tactic

/-! # Comparison of the ordinary shell on moving receiving rows -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary comparison propagates to the outgoing signed Taylor
rows, with the same kinetic subtraction in the torus and plane. -/
theorem selectedPositionOrdinaryShell_tendsto_of_incomingComparison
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
      let aP n l := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1))
        (fun m => (plane m).val) n l - nativePositionKineticContacts D g (j+1) n l
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
        haveI : Fact (0 < (R/2)*T L.val) := ⟨mul_pos (half_pos hR) Fact.out⟩
        let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        nativeJetFamilyMass (out.degree 0) (T L.val) κ ρ (R/2) (R/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts labels D g j L.val (fun m => (U L.val m).val) 0 -
            nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
              (fun m => (plane m).val) aP 0))
        (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hLip⟩ :=
    selectedPositionTorusShell_lipschitz_of_planeActivity_and_comparison P
  obtain ⟨θp, Γp, κp, hθp, hΓp, hκp, hFixed⟩ :=
    selectedPositionOrdinaryShellRows_fixedInput_tendsto P
  refine ⟨max θ θp, max Γ Γp, min κ₀ κp, hθ.trans_le (le_max_left _ _),
    le_trans hΓ (le_max_left _ _), lt_min hκ₀ hκp, ?_⟩
  intro i g j D R T hz hζ hin hout κ ρ hκpos hκcap hρ I labels hDirs U plane hκ hOrd V Δ hCmp aP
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
    nativePositionShellRowsT_withContacts labels D g j L.val Y
  let mass (L : {L : ℝ // 0 < L}) (U V : NativePositionWords out) :=
    haveI : Fact (0 < (R/2)*T L.val) :=
      ⟨mul_pos (half_pos hR) (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    nativeJetFamilyMass (out.degree 0) (T L.val) κ ρ (R/2) (R/2) (out.directions 0) (U 0 - V 0)
  let raw (L : {L : ℝ // 0 < L}) := rows L (fun m => (U L.val m).val)
  let fixed (L : {L : ℝ // 0 < L}) := rows L Y
  let target := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j Y aP
  have hTorus : Tendsto (fun L => mass L (raw L) (fixed L)) l (𝓝 0) := by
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
    let e (m : Fin 2) := nativeJetFamilyMass (out.degree m) (T L.val) κ ρ (R/2) (R/2)
      (out.directions m) (raw L m - fixed L m)
    change (∀ m, e m < ⊤) at hFinite
    change (∑ m, (e m).toReal) ≤ K * ∑ m, Δ L.val m at hBound
    have he := (Finset.single_le_sum (f := fun m => (e m).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (0 : Fin 2))).trans hBound
    change e 0 ≤ _
    rw [← ENNReal.ofReal_toReal (hFinite 0).ne]
    exact ENNReal.ofReal_le_ofReal he
  have hFixedPlane : Tendsto (fun L => mass L (fixed L) target) l (𝓝 0) := by
    have hDegree := hρΓ Γp (le_max_right _ _)
    obtain ⟨_, hTree, hReserve, _, _⟩ :=
      nativePositionShell_degree_reserves_of_inverse_divisor_guard ρ Γp hΓp hDegree _ _ hin hout
    change ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + 4 * Real.sqrt Γp ≤ (24/25:ℝ)*ρ at hTree
    have hSmall : ENNReal.ofReal θp * M ≤ 1/2 := by
      rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul hθp.le]
      rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num]
      apply ENNReal.ofReal_le_ofReal
      have h := (lt_div_iff₀ (show 0 < 4*θp by positivity)).mp
        (hActivity θp hθp (le_max_right _ _))
      nlinarith only [h]
    exact hFixed i g j hz labels Y κ ρ (ρ/2) ρ hκpos (hκcap.trans (min_le_right _ _))
      hρpos.le (half_pos hρpos) hρpos (hout.trans (by norm_num)) hReserve.1
      hReserve.2
      (hTree.trans (by linarith only [hρpos]))
      (by linarith only [hDegree, hρpos]) (by linarith only [hρpos]) hM hDirs hWin hM hSmall
  have hTotal := hTorus.add hFixedPlane
  rw [add_zero] at hTotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun L => ?_)
  let : Fact (0 < (R/2)*T L.val) :=
    ⟨mul_pos (half_pos hR) (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  exact nativeJetFamilyMass_sub_le (out.degree 0) (T L.val) κ ρ (R/2) (R/2)
    (out.directions 0) (raw L 0) (fixed L 0) (target 0)

/-- Each signed ordinary contact converges under the outgoing shell
comparison. The kinetic subtraction cancels in the contact difference. -/
theorem nativePositionOrdinaryTaylorContact_tendsto_of_shellComparison
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hρ : 0 < ρ)
    (U : ℝ → NativePositionWords labels) (Y : NativePositionWords labels) :
    let S := {L : ℝ // 0 < L}
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : S) := packet7InitialRadius D / 2 * L.val
    let l := comap Subtype.val atTop (α := S)
    let ζ := nativeDivisor D g (j+1)
    let qT (L : S) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
        (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) ζ (U L.val)
    let qP := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) ζ Y
    let kin := nativePositionKineticContacts D g (j+1)
    let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    Tendsto (fun L : S =>
      have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      haveI : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
      nativeJetFamilyMass (out.degree 0) (T L) κ ρ (R/2) (R/2) (out.directions 0)
        (nativePositionShellRowsT_withContacts labels D g j L.val (U L.val) 0 -
          nativePositionShellRowsP labels nativePositionLocalWordLabels D g j Y
            (fun m b => qP m b - kin m b) 0)) l (𝓝 0) →
    ∀ b : NativePositionLocalLabel 0, Tendsto (fun L => qT L 0 b) l (𝓝 (qP 0 b)) := by
  intro S R T l ζ qT qP kin out hCmp b
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hPos (L : S) : 0 < (R/2)*T L :=
    mul_pos (half_pos hR) (mul_pos (packet7InitialRadius_half_pos D) L.property)
  apply nativePositionContact_tendsto_of_comparisonMass nativePositionLocalWordLabels 0 b T κ ρ
    (R/2) hρ (half_pos hR) qT (fun _ => qP) (Eventually.of_forall hPos) _ tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCmp
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun L => ?_)
  let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  let : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
  let : Fact (0 < (R/2)*T L) := ⟨hPos L⟩
  rw [nativeJetFamilyMassAt, dite_eq_left (hPos L)]
  let rows := nativePositionShellRowsT_withContacts labels D g j L.val (U L.val)
  let plane := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j Y
    (fun m b => qP m b - kin m b)
  let w (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0) :=
    nativeJetMass (T L) κ ρ (R/2) (R/2) (out.directions 0 a) (rows 0 a - plane 0 a)
  change _ ≤ ∑' a, w a
  rw [nativePositionShellLabel_tsum]
  refine le_trans ?_ le_add_self
  refine le_trans ?_ le_add_self
  apply ENNReal.tsum_le_tsum
  intro a
  change _ ≤ nativeJetMass (T L) κ ρ (R/2) (R/2)
    (nativePositionLocalWordLabels.directions 0 a)
    (nativePositionContactAtoms nativePositionLocalWordLabels (fun m b => qT L m b - kin m b) 0 a -
      nativePositionContactAtoms nativePositionLocalWordLabels (fun m b => qP m b - kin m b) 0 a)
  apply le_of_eq
  congr 1
  ext E hE
  by_cases h0 : 0 ∈ E <;> simp [nativePositionContactAtoms, hE, h0]

end TiltedIsing.Impl.Reference.Packet7R1
