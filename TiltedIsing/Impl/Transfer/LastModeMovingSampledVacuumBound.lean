-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledVacuumPrefix
public import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import TiltedIsing.Impl.Transfer.LastModeMovingVacuumFieldUnits
import Mathlib.Tactic

/-! # Uniform vacuum bounds on the bare and absorbed stopped history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Compare the vacuum on the actual incoming torus charts with the
planar bulk density through the positive stop, with constants fixed
before the bounded-shape torus and character (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_torusVacuum_of_incomingChartBounds
    (κ H cstar Imax c₁ cΓ M₀ B₀ : ℝ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 < κ) (hH : 0 < H) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c cGram : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧ 0 < cGram ∧
    cGram = lastMode_physicalShellGramCost H Imax cstar c₁ cΓ ∧
    ∀ (stopCap rate : ℝ), 0 ≤ stopCap → 0 < rate →
    ∃ Cvac Cbulk : ℝ, 0 < Cvac ∧ 0 ≤ Cbulk ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    ∀ (g : SourceRGNormalizedShells) (input : ℕ → JetKernel D.shell.p),
    let s j := infraredScale D.shell (0 + j)
    let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
    ∀ (Λ ρ R δ : ℝ) (hρ : 0 < ρ), c₁ / cGram ≤ Λ → 0 ≤ δ →
    let M := M₀ * δ
    let B := B₀ * δ
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
    Λ * M ≤ 1 → Λ * R ≤ 1 →
    4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      let Γ := torusFirstStepModePeriodLattice T
      let N : ℝ := T.scale
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ (hτ : ∀ w z, ‖τ w z‖ = 1) (Jstop : ℕ),
      let last := Jstop + 1
      (∀ j < last, cstar ≤ N * s j) →
      (∀ j < last, s j ≤ 1) →
      (∀ j, SourceRGShellBounds D (0 + j) (κ + c) c₁ cΓ (g j)) →
      let ρ' := (5 / 4 : ℝ) * ρ
      ∀ (hf : ∀ j < last, (input j).FiniteAt κ ρ (s j)),
      (∀ j, (input j).FiniteAt (κ + c) ρ (s j)) →
      (∀ j < last, (input j).FiniteAt (κ + c) ρ' (s j)) →
      (∀ j, ((input j).normAt (κ + c) ρ (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ' (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ (s j)).toReal +
        B * Real.exp (-rate * Real.sqrt (N * s j)) ≤ R) →
      let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
        (χ (α j.succ)).compAddMonoidHom Γ.subtype
      ∀ hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1,
      ∀ {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
        (incoming : ℕ → FiniteVolumeJetChart Γ),
      N * s last ≤ stopCap →
      (∀ j < last, WitnessGridChartBalanced (incoming j)) →
      (∀ j (hj : j < last), ‖incoming j -
        (input j).periodizedChart Γ phase hphase κ ρ (s j) hκ.le hρ (hs j) (hf j hj)‖ ≤
          B * Real.exp (-rate * Real.sqrt (N * s j))) →
      let vacuum j r := grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid (g j))
          LinearMap.id (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j) (incoming j)) r)
      (∀ j < last, Summable (fun r => ‖vacuum j r‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧
      ‖(∑ j ∈ Finset.range last, ∑' r, vacuum j r) -
          (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ := by
  let b := min 1 (4 * H)⁻¹
  have hb : 0 < b := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  obtain ⟨K, c, hK, hc, hcle, hfull⟩ :=
    lastMode_vacuumRemainder_of_incomingChartBounds κ b cstar Imax hκ hb (min_le_left _ _) hcstar hI cap hcap
  obtain ⟨cGram, hGram, hcost, hGramEq, hgf⟩ :=
    lastMode_quotientShellBounds_of_planarShellBounds H cstar Imax c₁ cΓ hH hcstar hI hc₁ hcΓ
  refine ⟨K, c, cGram, hK, hc, hcle, hGram, hGramEq, ?_⟩
  intro stopCap rate hstopCap hrate
  obtain ⟨C, hC, hfull⟩ := hfull (H ^ 2 / 2) stopCap rate (by positivity) hstopCap hrate
  let W := max (250 * (K * c₁ / cGram)) 2
  refine ⟨C * (1 + 2 * (B₀ + M₀ * (W + 1))), (8 / 3) * M₀,
    mul_pos hC (by positivity [le_max_right (250 * (K * c₁ / cGram)) (2 : ℝ)]),
    by positivity, ?_⟩
  intro D hD g input s hs Λ ρ R δ hρ hΛ hδ M B Δvac hsmall hR hreserve
    T hshape hsize Γ N θ hθ τ hτ Jstop last hstop hscale₁ hreservedShells
    ρ' hf hb0 hb1 hmass0 hmass1 hmargin
    χ phase hphase d m grid site incoming hcap hincoming hprefix vacuum
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (T.scale.val : ℝ)
    exact_mod_cast (show 1 ≤ T.scale.val from T.scale.property)
  let basis := lastMode_shellPeriodBasis T
  have hlower (u : ℝ × ℝ) : b * N * momentumNorm u ≤ momentumNorm (basis.linear u) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right 1 (4 * H)⁻¹) (zero_le_one.trans hN)) (momentumNorm_nonneg _)).trans
        (lastMode_shellPeriodBasis_lower T hH hshape u)
  have hV : (Fintype.card Q[Γ] : ℝ) ≤ H ^ 2 / 2 * N ^ 2 := by
    rw [show Fintype.card Q[Γ] = rgTorusVolume T from witnessLastMode_card_modeQuotient T]
    exact rgTorusVolume_le_of_shape T H hH hshape
  have hd : N ≤ d := lastMode_shellGrid_card_ge_scale T hH hshape hsize grid
  have hΛ₀ : 0 ≤ Λ := (div_pos hc₁ hGram).le.trans hΛ
  have hS (j : ℕ) : SourceRGShellBounds D (0 + j) κ c₁ cΓ (g j) :=
    lastMode_sourceShellBounds_weakenWeight hκ.le (le_add_of_nonneg_right hc.le) (hreservedShells j)
  have hlift (j : ℕ) (l m : JetLeg) :=
    lastMode_liftedShellLine_of_sourceBounds (hreservedShells j) hGram τ hτ l m
  have hgf (j : Fin last) := hgf T hshape τ hτ D hD (0 + j.val) κ (g j.val)
    (hS j.val) (hstop j.val j.isLt)
  choose L W' hJ hL hW using fun j => (hgf j).2
  let L' j := if hj : j < last then L ⟨j, hj⟩ else 0
  let W'' j := if hj : j < last then W' ⟨j, hj⟩ else 0
  obtain ⟨htorus, _, _, hbulk, _, herror⟩ := hfull D hD 0 Γ basis N hN hlower θ hθ hτ
    g input last c₁ cΓ cGram Λ ρ M R B hρ hGram hΛ₀
    (mul_nonneg hB₀ hδ) (mul_nonneg hM₀ hδ) hsmall hR hcost hreserve
    hstop hscale₁ (fun j _ => lastMode_outerShell_chartRadius_lt_pi D (0 + j)) hS L' W''
    (fun j hj => by simpa only [L', W'', dite_eq_left hj] using hJ ⟨j, hj⟩)
    (fun j hj => by simpa only [L', dite_eq_left hj] using hL ⟨j, hj⟩)
    (fun j hj => by simpa only [W'', dite_eq_left hj] using hW ⟨j, hj⟩)
    (fun j l m => by
      simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using (hlift j l m).1)
    (fun j l m => by
      simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using
        (hlift j l m).2.trans (div_le_div_of_nonneg_right hΛ (sq_nonneg _)))
    (fun j hj l m =>
      ((hgf ⟨j, hj⟩).1 l m).trans (div_le_div_of_nonneg_right hΛ (sq_nonneg _)))
    hf hb0 hb1 hmass0 hmass1 hmargin
    hphase grid site (fun _ => LinearMap.id) incoming hincoming hprefix hV hd
  have hbase : 0 < last := Nat.zero_lt_succ _
  have hsquare : (s 0) ^ 2 ≤ 1 := pow_le_one₀ (hs 0).le (hscale₁ 0 hbase)
  refine ⟨htorus, hbulk.trans ?_, ?_⟩
  · calc
      (8 / 3) * (s 0) ^ 2 * M ≤ (8 / 3) * 1 * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsquare (by norm_num)) (mul_nonneg hM₀ hδ)
      _ = (8 / 3) * M₀ * δ := by dsimp only [M]; ring
  · have h := herror hcap
    rw [show Fintype.card Q[Γ] = rgTorusVolume T from witnessLastMode_card_modeQuotient T] at h
    exact h.trans (by
      change C * (2 * (B + M * (W + 1))) ≤ _
      dsimp only [B, M]
      calc
        _ = (C * (2 * (B₀ + M₀ * (W + 1)))) * δ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le) hδ)

set_option backward.isDefEq.respectTransparency false in
/-- The planar vacuum density sums the bare annulus and the complete
absorbed history. The finite stopped history has one more input shell
than the number of absorptions. The outgoing bare chart may already
carry the first field normalization. The estimates use the same planar
series and uniform chart budgets (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledBareAbsorbedVacuum_of_incomingBounds
    (κ H cstar Imax c₁ cΓ M₀ B₀ : ℝ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 < κ) (hH : 0 < H) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c cGram : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧ 0 < cGram ∧
    cGram = lastMode_physicalShellGramCost H Imax cstar c₁ cΓ ∧
    ∀ (stopCap rate : ℝ), 0 ≤ stopCap → 0 < rate →
    ∃ Cvac Cbulk : ℝ, 0 < Cvac ∧ 0 ≤ Cbulk ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    ∀ (g : SourceRGNormalizedShells) (ζ : ℕ → ℂ) (input : ℕ → JetKernel D.shell.p),
    let s j := infraredScale D.shell (0 + j)
    let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
    ∀ (Λ ρ R δ : ℝ) (hρ : 0 < ρ), c₁ / cGram ≤ Λ → 0 ≤ δ →
    let M := M₀ * δ
    let B := B₀ * δ
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
    Λ * M ≤ 1 → Λ * R ≤ 1 →
    4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      let Γ := torusFirstStepModePeriodLattice T
      let N : ℝ := T.scale
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ (hτ : ∀ w z, ‖τ w z‖ = 1) (Jstop : ℕ),
      let last := Jstop + 1
      (∀ j < last, cstar ≤ N * s j) →
      (∀ j < last, s j ≤ 1) →
      (∀ j, SourceRGShellBounds D (0 + j) (κ + c) c₁ cΓ (g j)) →
      let ρ' := (5 / 4 : ℝ) * ρ
      ∀ (hf : ∀ j < last, (input j).FiniteAt κ ρ (s j)),
      (∀ j, (input j).FiniteAt (κ + c) ρ (s j)) →
      (∀ j < last, (input j).FiniteAt (κ + c) ρ' (s j)) →
      (∀ j, ((input j).normAt (κ + c) ρ (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ' (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ (s j)).toReal +
        B * Real.exp (-rate * Real.sqrt (N * s j)) ≤ R) →
      let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
        (χ (α j.succ)).compAddMonoidHom Γ.subtype
      ∀ hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1,
      ∀ {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (_site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
        (t : ℕ → ℂ) (A shift : ℕ → FiniteVolumeJetChart Γ)
        (U₀ : FiniteVolumeJetChart Γ),
      A 0 = 0 →
      N * s last ≤ stopCap →
      WitnessGridChartBalanced U₀ →
      (∀ j < last, WitnessGridChartBalanced (A j)) →
      (∀ j < last, WitnessGridChartBalanced (shift j)) →
      let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ A shift U₀
      (∀ j (hj : j < last), ‖U j + A j -
        (input j).periodizedChart Γ phase hphase κ ρ (s j) hκ.le hρ (hs j) (hf j hj)‖ ≤
          B * Real.exp (-rate * Real.sqrt (N * s j))) →
      (∀ j < last, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j)
        κ ρ (s j) cGram hρ (hs j) (ζ j) (U j + A j) r‖)) →
      let bareOrders r := finiteVolumeBBFGridOrderChart Γ d τ (g 0) κ ρ (s 0) cGram
        hρ (hs 0) (ζ 0) U₀ r
      let initial := witnessGridChartAlternating Γ τ hτ κ ρ (s 0 / 2) hρ (half_pos (hs 0))
        (∑' r, bareOrders r) + shift 0
      let absorbed := lastModeSampledChartHistory Γ d τ hτ (fun j => g (j + 1)) κ ρ
        (fun j => s (j + 1)) (fun _ => cGram) hρ (fun j => hs (j + 1))
        (fun j => ζ (j + 1)) (fun j => A (j + 1)) (fun j => shift (j + 1)) initial
      let bare r := grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid (g 0))
          LinearMap.id (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s 0) U₀) r)
      let rest j r := grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid (g (j + 1)))
          (t (j + 1) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
          (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s (j + 1))
            (absorbed j + A (j + 1))) r)
      Summable (fun r => ‖bare r‖) ∧ (∀ j < Jstop, Summable (fun r => ‖rest j r‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧
      ‖((∑' r, bare r) + ∑ j ∈ Finset.range Jstop, ∑' r, rest j r) -
          (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ := by
  obtain ⟨K, c, cGram, hK, hc, hcle, hGram, hGramEq, hVac⟩ :=
    lastMode_torusVacuum_of_incomingChartBounds κ H cstar Imax c₁ cΓ M₀ B₀
      hc₁ hcΓ hM₀ hB₀ hκ hH hcstar hI cap hcap
  refine ⟨K, c, cGram, hK, hc, hcle, hGram, hGramEq, ?_⟩
  intro stopCap rate hstopCap hrate
  obtain ⟨Cvac, Cbulk, hVacPos, hBulk, hVac⟩ := hVac stopCap rate hstopCap hrate
  refine ⟨Cvac, Cbulk, hVacPos, hBulk, ?_⟩
  intro D hD g ζ input s hs Λ ρ R δ hρ hΛ hδ M B Δvac hsmall hR hreserve
    T hshape hsize Γ N θ hθ τ hτ Jstop last hstop hscale₁ hreservedShells
    ρ' hf hb0 hb1 hmass0 hmass1 hmargin
    χ phase hphase d m grid site t A shift U₀ hA0 hcap
    hU₀ hA hshift U hprefix horders bareOrders initial absorbed bare rest
  have hU (j : ℕ) (hj : j ≤ last) : WitnessGridChartBalanced (U j) := by
    induction j with
    | zero => exact hU₀
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) _
        (witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j) cGram hρ (hs j) (ζ j)
          (U j + A j) ((ih hj'.le).add (hA j hj')) (horders j hj').of_norm)).add (hshift j hj')
  obtain ⟨htorus, hbulk, hrem⟩ := hVac D hD g input Λ ρ R δ hρ hΛ hδ hsmall hR hreserve
    T hshape hsize θ hθ hτ Jstop hstop hscale₁ hreservedShells hf hb0 hb1 hmass0 hmass1 hmargin
    hphase grid site (fun j => U j + A j) hcap (fun j hj => (hU j hj.le).add (hA j hj)) hprefix
  let vacuum j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
    (finiteVolumeBBFGridCovariance Γ τ grid (g j))
    (t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
    (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j) (U j + A j)) r)
  let vacuumId j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
    (finiteVolumeBBFGridCovariance Γ τ grid (g j))
    LinearMap.id (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j) (U j + A j)) r)
  have hread : vacuumId = vacuum := by
    funext j r
    exact (lastMode_vacuumLogCoefficient_outputMap _ _ _ _).symm
  change (∀ j < last, Summable (fun r => ‖vacuumId j r‖)) at htorus
  change ‖(∑ j ∈ Finset.range last, ∑' r, vacuumId j r) -
    (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ at hrem
  rw [hread] at htorus hrem
  obtain ⟨_, _, hbare, hrest, hsum⟩ :=
    lastMode_sampledVacuum_eq_bare_add_absorbed Γ D.shell.p τ hτ grid g κ ρ s (fun _ => cGram)
      hρ hs ζ t A shift U₀ hA0
  change vacuum 0 = bare at hbare
  change ∀ j, vacuum (j + 1) = rest j at hrest
  have hsumStop := hsum Jstop
  change (∑ j ∈ Finset.range (Jstop + 1), ∑' r, vacuum j r) =
    (∑' r, bare r) + ∑ j ∈ Finset.range Jstop, ∑' r, rest j r at hsumStop
  refine ⟨?_, ?_, hbulk, ?_⟩
  · rw [← hbare]
    exact htorus 0 (Nat.zero_lt_succ _)
  · intro j hj
    rw [← hrest]
    exact htorus (j + 1) (Nat.succ_lt_succ hj)
  · rw [← hsumStop]
    exact hrem

end TiltedIsing.Impl.Transfer
