-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferInitialWords
public import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.RG.UVPhysicalOddField
import Mathlib.Tactic

/-! # Actual cutoff limit of the moving UV initial column -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem nativeTransferInitial_cutoff_coord_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (N : ℤ) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : ¬ (2 ≤ u.card ∧ Even u.card)) :
    (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n -
      nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n) = 0 := by
  by_cases he : Even u.card
  · have h0 : u.card = 0 := by
      obtain ⟨k,hk⟩ := he
      by_contra h
      exact hu ⟨by omega, ⟨k,hk⟩⟩
    rw [Finset.card_eq_zero.mp h0]
    change scalarPart (_ - _ • _) = 0
    simp only [nativeUVCalibratedTransferInsertion, nativeSourceUnitAtTransfer, map_sub, map_smul,
      scalarPart_gmt20NativeLogInsertion, map_sum, scalarPart_mul, scalarPart_phiMode,
      zero_mul, smul_zero, Finset.sum_const_zero, sub_zero]
  · apply packet9UV_coord_eq_zero_of_parity u (Nat.not_even_iff_odd.mp he)
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let m := irDim (gmt20NativeUVRadius N) L
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
    let J := gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L n))
    have hV : parityMap _ V = V := parityMap_nativeUVVertex _ _ _ _ _ _
    have hJ : parityMap _ J = J := packet9UVSourceInsertion_parity _ _ _ _ _
    have hSub (X : Alg m) (hX : parityMap _ X = X) :
        parityMap _ (substitute X) = substitute X := by
      have hMap := @Packet7R1.parityMap_exteriorMap (Gen m) (Gen m) _ _ _ _ (shiftGen (m := m)) X
      exact hMap.trans (congrArg (fun Y : Alg m => substitute Y) hX)
    have hU : parityMap _ (expTrunc (substitute V)) = expTrunc (substitute V) := by
      exact parityMap_expTrunc (hSub V hV)
    have hW : parityMap _ (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) =
      gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N :=
      parityMap_nativeUVWeight _ _ _ _ _ _ _
    let Y := partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
      (expTrunc (substitute V) * substitute J)
    have hY : parityMap _ Y = Y := by
      dsimp only [Y]
      rw [Packet7R1.parityMap_partialWick, map_mul, hU, hSub J hJ]
    have hB : parityMap _ (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L Y) =
        gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L Y := by
      unfold gmt20NativeRestrictModes
      rw [@Packet7R1.parityMap_exteriorMap (Gen m) (Gen (irDim c L)) _ _ _ _, hY]
    have hI : parityMap _ (nativeUVCalibratedTransferInsertion D g w L N n) =
        nativeUVCalibratedTransferInsertion D g w L N n := by
      unfold nativeUVCalibratedTransferInsertion
      rw [map_smul, parityMap_nativeLogInsertion hW hB]
    simp only [map_sub, map_smul, hI, nativeSourceUnitAtTransfer, map_sum, map_mul,
      parityMap_phiMode, neg_mul_neg]

/-- The moving UV seed is obtained by coordinatewise cutoff removal.
Its zero-transfer fibre is the calibrated native insertion used by the
mixed column consumer. The very same measures represent the trimmed seed. -/
theorem selectedNativeUVTransfer_initialWords_cutoffLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L), ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let window : Window := ⟨D, L, hL, 0⟩
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      let α := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * (nativeDivisor D g 0)⁻¹ -
        nativeFiniteDensity D g w L 0
      let labels := nativeInitialColumnLabels (decide (w = 1))
      let ζ := (nativeDivisor D g 0)⁻¹
      ∃ (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (X₀ : (ℤ × ℤ) → Alg (irDim c L)),
        let U := nativeInitialColumnWords (decide (w = 1)) μ (α * nativeSourceUnitAtomAmplitude D g 0)
        let Udiv (l : NativeUVMarkedIndex ⊕ Unit) := ζ^(labels.degree 1 l/2) • U l
        nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U ≤ ENNReal.ofReal (C*‖g‖) ∧
        nativeJetFamilyMass (labels.degree 1) T κ (ρ/Real.sqrt 2) 1 1 (labels.directions 1) Udiv ≤
          ENNReal.ofReal (C*‖g‖) ∧
        X₀ 0 = nativeCalibratedInsertion D g w L 0 ∧
        ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))),
          Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
            atTop (𝓝 ((basis _).coord u (X₀ n))) ∧
          HasSum (fun l : NativeUVMarkedIndex ⊕ Unit => (basis _).coord u
            (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U l)))
            ((basis _).coord u (X₀ n - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n)) ∧
          HasSum (fun l : NativeUVMarkedIndex ⊕ Unit => (basis _).coord u
            (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (Udiv l)))
            ((basis _).coord u (rescaleEven ζ
              (X₀ n - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n))) := by
  classical
  obtain ⟨κ, hκ, hUV⟩ := selectedNativeUVTransfer_initialWords_mass_and_limit P
  obtain ⟨d₀, hd₀, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨d₁, _, hd₁, _, hKin⟩ := selectedNativeUV_kinetic_le P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d, C, hd, hC, hRows⟩ := hUV ρ hρ
  refine ⟨min d (min d₀ d₁), C, lt_min hd (lt_min hd₀ hd₁), hC, ?_⟩
  intro i D c
  filter_upwards [hRows i] with L hRowsL
  intro hL g hg w T window hT hRT α labels ζ
  obtain ⟨μ, hMass, hWords⟩ := hRowsL hL g (ball_subset_ball (min_le_left ..) hg) w
  let U := nativeInitialColumnWords (decide (w = 1)) μ (α * nativeSourceUnitAtomAmplitude D g 0)
  let b := basis (irDim c L)
  let term n (u : Finset (Fin (4*irDim c L))) (l : NativeUVMarkedIndex ⊕ Unit) :=
    b.coord u (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U l))
  let unit n := nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n
  let cut n (N : ℤ) := nativeUVCalibratedTransferInsertion D g w L N n - unit n
  have hCoord (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))) :
      Summable (term n u) ∧ Tendsto (fun N => b.coord u (cut n N)) atTop (𝓝 (∑' l, term n u l)) := by
    as_aux_lemma =>
      by_cases hu : 2 ≤ u.card ∧ Even u.card
      · obtain ⟨v, hs, hV⟩ := hWords n u hu.1 hu.2
        exact ⟨hs.summable, hs.tsum_eq.symm ▸ hV⟩
      · have hterm (l : NativeUVMarkedIndex ⊕ Unit) : term n u l = 0 := by
          have hDegree : 2 ≤ labels.degree 1 l := by
            cases l with
            | inl l => exact l.1.property.1
            | inr _ => exact le_rfl
          have hNe : u.card ≠ labels.degree 1 l := fun he => hu (he.symm ▸ ⟨hDegree, labels.even 1 l⟩)
          exact finiteWindowTransferWord_coord_eq_zero_of_card_ne window
            (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U l) u hNe
        have hCut (N : ℤ) : b.coord u (cut n N) = 0 :=
          nativeTransferInitial_cutoff_coord_eq_zero D g w L N n u hu
        rw [show term n u = fun _ => 0 from funext hterm, tsum_zero]
        exact ⟨summable_zero, tendsto_const_nhds.congr (fun N => (hCut N).symm)⟩
  let X₀ n := (∑ u, (∑' l, term n u l) • b u) + unit n
  have hX (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))) :
      b.coord u (X₀ n - unit n) = ∑' l, term n u l := by
    as_aux_lemma =>
      rw [show X₀ n - unit n = ∑ u, (∑' l, term n u l) • b u from add_sub_cancel_right _ _]
      simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hLimit (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))) :
      Tendsto (fun N => b.coord u (nativeUVCalibratedTransferInsertion D g w L N n))
        atTop (𝓝 (b.coord u (X₀ n))) := by
    have h := (hCoord n u).2.add (tendsto_const_nhds (x := b.coord u (unit n)))
    rw [← hX n u] at h
    simp only [cut, map_sub, sub_add_cancel] at h
    exact h
  have hcal := (hGuard i w g (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg)).2.1
  have hRatio : ‖nativeStepRatio D g 0‖ ≤ 1/2 := (hKin i g ((mem_ball_zero_iff.mp hg).trans_le
    ((min_le_right ..).trans (min_le_right ..)))).2.1
  have hInv : ‖ζ‖ ≤ 2 := by
    have hDiv : 1/2 ≤ ‖nativeDivisor D g 0‖ := by
      have h := norm_sub_le (1 + nativeStepRatio D g 0) (nativeStepRatio D g 0)
      rw [add_sub_cancel_right, norm_one] at h
      change 1/2 ≤ ‖1 + nativeStepRatio D g 0‖
      linarith
    rw [show ‖ζ‖ = ‖nativeDivisor D g 0‖⁻¹ by exact norm_inv _]
    exact (inv_le_inv₀ (by linarith) (by norm_num)).2 hDiv |>.trans_eq (by norm_num)
  have hScaled : nativeJetFamilyMass (labels.degree 1) T κ (ρ/Real.sqrt 2) 1 1 (labels.directions 1)
      (fun l => ζ^(labels.degree 1 l/2) • U l) ≤ ENNReal.ofReal (C*‖g‖) := by
    refine (ENNReal.tsum_le_tsum fun l => nativeSquareSource_inputDegreeReserve T κ ρ 1 1 2
      (by norm_num) (zero_le_one.trans hρ) (by norm_num) ζ hInv (labels.directions 1 l) (U l)).trans hMass
  let hFinite (l : NativeUVMarkedIndex ⊕ Unit) : IsFiniteMeasure (U l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ.le (zero_lt_one.trans_le hρ)
      zero_lt_one (labels.positive 1 l) (labels.directions 1 l) (U l)
      ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨μ, X₀, hMass, hScaled, nativeUVCalibratedTransferInsertion_zero_eq_of_coordinate_limits
    D g w hL hcal (X₀ 0) (hLimit 0), ?_⟩
  intro n u
  have hSum : HasSum (term n u) (b.coord u (X₀ n - unit n)) := (hX n u).symm ▸ (hCoord n u).1.hasSum
  refine ⟨hLimit n u, hSum, ?_⟩
  change HasSum (fun l => b.coord u (finiteWindowTransferWord window (labels.colors 1 l)
    (labels.directions 1 l) (fun _ => n) (ζ^(labels.degree 1 l/2) • U l)))
    (b.coord u (rescaleEven ζ (X₀ n - unit n)))
  rw [coord_rescaleEven]
  refine (hSum.mul_left _).congr_fun fun l => ?_
  rw [finiteWindowTransferWord_rescale, coord_rescaleEven]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
