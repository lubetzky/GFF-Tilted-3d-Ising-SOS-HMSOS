-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedActivity
public import TiltedIsing.Impl.Reference.LabelledNorm
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingUniform

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A degree reserve pays for the number of ordered ordinary words.
The resulting prices are independent of the coupling, period and
coefficient measures, so the same prices apply on a complex disc. -/
theorem wardOrdinaryWordMajorant_of_degreeReserve (ρ : ℝ) (hρ : 0 < ρ)
    (cap : ℝ≥0∞) :
    let a := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ
    ∃ E : SelectedScalarInputWord → ℝ≥0∞, (∑' q, E q) ≤ 2 * cap ∧
      ∀ (T κ R : ℝ) [Fact (0 < R*T)]
        (V : ∀ q : SectorWord 0, VectorMeasure ((Fin q.1 ⊕ Fin 0) → ℝ × ℝ) ℂ),
        nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ a R R
          (fun q => selectedPlaneDirections ∘ q.2.1) V ≤ cap →
        ∀ q : SelectedScalarInputWord,
          nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2) (V ⟨q.1.val, q.2, Fin.elim0⟩) ≤ E q := by
  classical
  intro a
  let n := Fintype.card SelectedPlaneLeg
  let : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  let k : ℝ := (2 * (n : ℝ))⁻¹
  let E (q : SelectedScalarInputWord) := ENNReal.ofReal (k ^ q.1.val) * cap
  refine ⟨E, ?_, ?_⟩
  · let I := Σ f : ℕ, Fin f → SelectedPlaneLeg
    let ι (q : SelectedScalarInputWord) : I := ⟨q.1.val, q.2⟩
    have hι : Function.Injective ι := by
      rintro ⟨⟨f, hf⟩, u⟩ ⟨⟨g, hg⟩, v⟩ h
      have hfg := congrArg Sigma.fst h
      change f = g at hfg
      subst g
      have huv : u = v := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst v
      rfl
    refine (ENNReal.tsum_comp_le_tsum_of_injective hι
      (fun q : I => ENNReal.ofReal (k ^ q.1) * cap)).trans ?_
    rw [ENNReal.tsum_sigma']
    have hDegree (f : ℕ) :
        (∑' _ : Fin f → SelectedPlaneLeg, ENNReal.ofReal (k ^ f) * cap) =
          (2⁻¹ : ℝ≥0∞)^f * cap := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      have hCard : ((Fintype.card SelectedPlaneLeg ^ f : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((n : ℝ)^f) := by simp [n]
      rw [hCard, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      have hHalf : (n : ℝ) * k = 2⁻¹ := by dsimp [k]; field_simp
      rw [hHalf, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat]
    simp only [hDegree, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, le_rfl]
  · intro T κ R _ V hV q
    let p : SectorWord 0 := ⟨q.1.val, q.2, Fin.elim0⟩
    let dirs := selectedPlaneDirections ∘ q.2
    have hScale : k * a = ρ := by dsimp [a, k, n]; field_simp
    have hMass : nativeJetMass T κ ρ R R dirs (V p) =
        ENNReal.ofReal (k ^ q.1.val) * nativeJetMass T κ a R R dirs (V p) := by
      unfold nativeJetMass
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← hScale, mul_pow]
      ring
    rw [hMass]
    exact mul_le_mul' le_rfl ((ENNReal.le_tsum (f := fun p : SectorWord 0 =>
      nativeJetMass T κ a R R (selectedPlaneDirections ∘ p.2.1) (V p)) p).trans hV)

/-- On the selected member, the ordinary receiving rows on one complex
disc can pay the word-counting reserve and any positive activity threshold
before the period, depth and coupling are fixed. -/
theorem selectedWardOrdinaryReceivingRows_with_wordReserve
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    (θ η κCap ρMin : ℝ) (hθ : 0 < θ) (hη : 0 < η) (hκCap : 0 < κCap) (hρMin : 0 < ρMin) :
    let D := packet7C3SelectedChart P
    ∃ d κ ρ e : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ κCap ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < e ∧
      θ * (2 * e) ≤ η ∧
      ∀ i,
        (∀ g ∈ ball (0 : ℂ) d, ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ 1/201) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, nativeReceivingVacuum (D i) g L j ≠ 0) ∧
        ∃ u : ℂ → ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          SelectedOrdinaryUniformReceivingRows (D i) d κ
            ((2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ) e u := by
  let N : ℝ := 2 * (Fintype.card SelectedPlaneLeg : ℝ)
  let : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
  have hCard : 0 < (Fintype.card SelectedPlaneLeg : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  have hN : 0 < N := mul_pos (by norm_num) hCard
  let Γ := max 1 ((N * ρMin / 20)^2)
  let ordinary := selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  obtain ⟨d, κ, A, e, _, hd, hκ, hκle, hA, hDegree, he, hAct, _, _, _, hRows⟩ :=
    ordinary.choose_spec.2 P (hs.trans (min_le_left ..)) (θ / η) Γ κCap
      (div_pos hθ hη) (le_max_left ..) hκCap
  let ρ := A/N
  have hρ : 0 < ρ := div_pos hA hN
  have hΓ : N * ρMin / 20 ≤ Real.sqrt Γ := by
    have h := Real.sqrt_le_sqrt (le_max_right 1 ((N * ρMin / 20)^2))
    rwa [Real.sqrt_sq (by positivity : 0 ≤ N * ρMin / 20)] at h
  have hFloor : ρMin ≤ ρ := by
    apply (le_div_iff₀ hN).mpr
    nlinarith only [hΓ, hDegree]
  have hSmall : θ * (2 * e) ≤ η := by
    have h := (div_le_iff₀ hη).mp (show θ * e / η ≤ 1/2 by simpa only [div_mul_eq_mul_div] using hAct)
    nlinarith only [h]
  have hWeight : N * ρ = A := by dsimp [ρ]; field_simp
  refine ⟨d, κ, ρ, e, hd, hκ, hκle, hρ, hFloor, he, hSmall, fun i => ?_⟩
  obtain ⟨hRatio, hVac, u, hu, _⟩ := hRows i
  exact ⟨hRatio, hVac, u, by change SelectedOrdinaryUniformReceivingRows _ _ _ (N * ρ) _ _; rw [hWeight]; exact hu⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
