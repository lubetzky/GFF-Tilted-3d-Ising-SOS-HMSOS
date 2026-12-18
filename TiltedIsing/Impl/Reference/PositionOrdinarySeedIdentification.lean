-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
public import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVSpatialReserve
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroInput
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import all TiltedIsing.Impl.Reference.SelectedKineticInput
import all TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import all TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.PositionShellMassLimit
import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # Fixed-period identification of the ordinary UV seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The two signed order families for an ordinary seed have the same
fixed-period cutoff and subsequently converge in variation to their plane orders. -/
@[expose] def OrdinaryUVSeedOrderLimits (t : ℝ) (ht : 0 < t)
    (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool)
    (V P : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : Prop :=
  let Side := {T : ℝ // 1 ≤ T}
  ∃ U W : Side → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    (∀ (T : Side) top r,
      let hT := zero_lt_one.trans_le T.property
      letI : Fact (0 < T.val) := ⟨hT⟩
      let C M := nativeUVC3TopCoefficient T t hT ht top 0 M r Fin.elim0 β
        (.inl ⟨0, by omega⟩)
      Tendsto (fun M => VectorMeasure.etvDist (U T r) (C M)) atTop (𝓝 0) ∧
      Tendsto (fun M => VectorMeasure.etvDist (W T r) (C M)) atTop (𝓝 0)) ∧
    ∀ r,
      Tendsto (fun T => VectorMeasure.etvDist (U T r) (V r)) atTop (𝓝 0) ∧
      Tendsto (fun T => VectorMeasure.etvDist (W T r) (P r)) atTop (𝓝 0)

private theorem ordinaryUVSeedOrderLimits_eq {t : ℝ} {ht : 0 < t}
    {f : ℕ} {hf : 2 ≤ f} {β : Fin f → Bool × Bool}
    {V P : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ}
    (h : OrdinaryUVSeedOrderLimits t ht f hf β V P) (r : ℕ) : V r = P r := by
  obtain ⟨U, W, hcut, hplane⟩ := h
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let C (T : {T : ℝ // 1 ≤ T}) (M : ℕ) :
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    have hT := zero_lt_one.trans_le T.property
    letI : Fact (0 < T.val) := ⟨hT⟩
    nativeUVC3TopCoefficient T t hT ht top 0 M r Fin.elim0 β
      (.inl ⟨0, by omega⟩)
  have hU (T : {T : ℝ // 1 ≤ T}) :
      Tendsto (fun M => VectorMeasure.etvDist (U T r) (C T M)) atTop (𝓝 0) :=
    (hcut T top r).1
  have hW (T : {T : ℝ // 1 ≤ T}) :
      Tendsto (fun M => VectorMeasure.etvDist (W T r) (C T M)) atTop (𝓝 0) :=
    (hcut T top r).2
  exact packet7C3Seed_plane_eq_of_iteratedCutoffLimits atTop C
    (fun T => U T r) (fun T => W T r) (V r) (P r) hU hW (hplane r).1 (hplane r).2

private theorem nativeCenteredZeroInput_coord_hasSum_withCutoffLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    let Side := {T : ℝ // 1 ≤ T}
    ∃ κ > 0, ∀ ρ : ℝ, 0 < ρ → ∃ d > 0, ∃ C > 0,
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (Uplane : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ f hf (β : Fin f → Bool × Bool) (w : K) r, 0 < r → ∀ ω : Bool,
          (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          Uplane f hf β w r = 0) ∧
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool)
          (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ),
          let hL := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M => VectorMeasure.etvDist (U f hf β w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r
              Fin.elim0 β (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) (η : ℝ≥0∞), 0 < η →
          ∀ᶠ T in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U f hf β w T r) (Uplane f hf β w r) ≤ η) ∧
        (∀ (w : K) (T : Side) (u : ℂ), ‖u‖ < d →
          letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
          let A (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            ∑ β, ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
              ∂(U f hf β w T r).variation
            else 0
          (∑' f : ℕ, ENNReal.ofReal (ρ^f) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f (r+1)) ≤ ENNReal.ofReal (C * ‖u‖)) ∧
        ∀ (G : AdaptedInfraredCutoffData) (hG : packet7InitialRadius G / 2 ∈ K),
          let P := packet7C3Parameters G
          let c := packet7InitialRadius G
          let s := c/2
          ∀ (L : ℝ), 0 < L → ∀ (hSide : 1 ≤ s*L),
          let T := s*L
          let side : Side := ⟨T, hSide⟩
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let w : K := ⟨s, hG⟩
          let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < d →
          let z := nativeStepRatio G g 0
          let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
          let J := rescaleEven (1 + z)⁻¹ (V - nativeCenteredKinetic P c L 0 z)
          ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
            let ordinary (r : ℕ) :=
              (g / (P.discriminant : ℂ))^(r+1) *
                ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
                  (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
                ∂[ContinuousLinearMap.mul ℝ ℂ;
                  referenceUV_restoreCoefficient T (U u.card hu β w side (r+1))]
            let kinetic :=
              ∑ v : ℤˣ, ∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ 2
                (fun i => packet7C3RetainedPositionProbe c L T a
                  (decide (v = 1), i = 0) (y (.inl i))))
                ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T
                  (nativeCenteredC3KineticCoefficient P s T 0 z a v)]
            HasSum (fun r : ℕ => (1+z)⁻¹ ^ (u.card/2) *
              (ordinary r - if r = 0 then kinetic else 0)) ((basis _).coord u J) := by
  intro Side
  obtain ⟨κ, hκ, hPeriod⟩ := nativeUV_ordinaryPeriodMass_withSpatialReserve_on_compact K hK hpos
  obtain ⟨γ, hγ, hRestart⟩ := nativeOrdinaryUVRestart_coord_hasSum_of_pinnedLimits K hK hpos
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d, hd, C, hC, δ, hδ, U, Uplane, hU, hmass⟩ := hPeriod ρ hρ
  refine ⟨min d γ, lt_min hd hγ, C, hC, U, Uplane, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf β w r hr ω hω
    obtain ⟨B, hB, hCut, hVolume⟩ := hU f hf β
    refine packet7C3PlaneOrdinary_eq_zero_of_geometricLimits hpos β
      (.inl ⟨0, by omega⟩) (U f hf β) (Uplane f hf β)
      hB (ENNReal.ofReal_pos.mpr hδ) ?_ hVolume w hr ω hω
    intro w L top M
    letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_).trans (hCut w L top M)
    change _ ≤ _
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
  · intro f hf β w L top r hL
    letI : Fact (0 < L.val) := ⟨hL⟩
    obtain ⟨B, hB, hcut, _⟩ := hU f hf β
    let weight (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :=
      nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x)
    refine ordinaryPinnedRestart_etvDist_tendsto (Q := ENNReal.ofReal δ ^ r)
      (B := B) weight (fun _ => nativeUVWeight_one_le κ hκ.le _) _ _
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      hB fun M => (ENNReal.le_tsum r).trans (hcut w L top M)
  · intro f hf β r η hη
    obtain ⟨_, _, _, hplane⟩ := hU f hf β
    exact hplane r η hη
  · intro w T u hu
    exact hmass w T u (hu.le.trans (min_le_left _ _))
  · intro G hG P c s L hL hSide T side w a g hg z V J u hu ordinary kinetic
    have hOrd : HasSum ordinary ((basis _).coord u V) := by
      obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
      let hT : 0 < T := mul_pos hs hL
      let periodPositive : Fact (0 < T) := ⟨hT⟩
      let j : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
      let W β (M r : ℕ) :=
        nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β j
      have hLim (β : Fin u.card → Bool × Bool) (r : ℕ) :
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U u.card hu β w side (r+1))
            (W β M r)) atTop (𝓝 0) := by
        obtain ⟨B, hB, hcut, _⟩ := hU u.card hu β
        let weight (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :=
          nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
        let Q := ENNReal.ofReal δ ^ (r+1)
        refine ordinaryPinnedRestart_etvDist_tendsto (Q := Q) (B := B) weight
          (fun _ => nativeUVWeight_one_le κ hκ.le _) _ _ (pow_ne_zero _
            (ENNReal.ofReal_pos.mpr hδ).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB ?_
        intro M
        exact (ENNReal.le_tsum (r+1)).trans (hcut w side top M)
      have hFin (β : Fin u.card → Bool × Bool) (r : ℕ) :
          IsFiniteMeasure (U u.card hu β w side (r+1)).variation := by
        obtain ⟨M, hM⟩ := ((hLim β r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
        let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
        obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
        have hW : IsFiniteMeasure (W β M r).variation :=
          topCoefficient_finiteVariation (r := r+1) T hT s hs
            (Hpot T hT hSide).continuous top 0 M Fin.elim0 β j
        exact finiteVariation_of_etvDist_lt_top _ (W β M r) hM
      exact hRestart G hG L hL hs hSide k hk top (htop L hL) u hu
        (fun β r => U u.card hu β w side (r+1)) hFin hLim g (hg.trans_le (min_le_right _ _))
    have hs : 0 < s := hpos hG
    letI periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    have hc : c = 2*s := by dsimp only [s]; ring
    have ha : a ≠ 0 := by
      dsimp only [a]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (mul_pos (pow_pos hs _) P.sqrtDisc_pos)).ne')
    have hKin : (basis _).coord u (nativeCenteredKinetic P c L 0 z) = kinetic :=
      nativeCenteredKinetic_coord_eq_restoredPairings P hc hs hL 0 z a ha u
    have hsK : HasSum (fun r : ℕ => if r = 0 then kinetic else 0) kinetic := hasSum_ite_eq 0 kinetic
    have h := (hOrd.sub hsK).mul_left ((1+z)⁻¹ ^ (u.card/2))
    change HasSum _ ((basis _).coord u (rescaleEven (1 + z)⁻¹
      (V - nativeCenteredKinetic P c L 0 z)))
    rw [coord_rescaleEven, map_sub, hKin]
    exact h

private theorem selectedCenteredZeroInput_signedBudget_withCutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
    let Side := {T : ℝ // 1 ≤ T}
    have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
    ∃ κ > 0, ∀ ρ : ℝ, 0 < ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (Uplane : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ f hf (β : Fin f → Bool × Bool) (w : K) r, 0 < r → ∀ ω : Bool,
          (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          Uplane f hf β w r = 0) ∧
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool)
          (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ),
          let hL := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M => VectorMeasure.etvDist (U f hf β w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r
              Fin.elim0 β (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) (η : ℝ≥0∞), 0 < η →
          ∀ᶠ T in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U f hf β w T r) (Uplane f hf β w r) ≤ η) ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
          let G := packet7C3SelectedChart P i
          let Q := packet7C3Parameters G
          let c := packet7InitialRadius G
          let v := c/2
          let z := nativeStepRatio G g 0
          let coupling := g / (Q.discriminant : ℂ)
          let a : ℂ := (Real.sqrt (v^3 * Q.sqrtDisc) : ℂ)⁻¹
          (∀ ω : ℤˣ,
            let m q := a^2 * (v : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q
            let μplane := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map
              nativeCenteredKineticPositions
            IsFiniteMeasure μplane.variation ∧ Tendsto
              (fun T : ℝ => (nativeCenteredC3KineticCoefficient Q v T 0 z a ω -
                μplane).variation Set.univ) atTop (𝓝 0)) ∧
          ∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ v*L),
          let T := v*L
          let side : Side := ⟨T, hSide⟩
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let w : K := ⟨v, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
          let μ := nativeCenteredC3KineticCoefficient Q v T 0 z a
          let J := rescaleEven (1+z)⁻¹
            (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
              nativeCenteredKinetic Q c L 0 z)
          let mass (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * coupling^(r+1)‖ₑ *
              ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x
                ∂(U f hf β w side (r+1)).variation
            else 0
          let kinMass := ‖(1+z)⁻¹‖ₑ * ∑ ω : ℤˣ,
            ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(μ ω).variation
          nativeDivisor G g 0 ≠ 0 ∧
          (∀ᶠ N : ℤ in atTop, scalarPart
            (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
          (∑' f, ENNReal.ofReal (ρ^f) * mass f) +
            ENNReal.ofReal (ρ^2) * kinMass ≤ ENNReal.ofReal (C * ‖g‖) ∧
          (∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
            let ordinary (r : ℕ) :=
              coupling^(r+1) * ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
                (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
                ∂[ContinuousLinearMap.mul ℝ ℂ;
                  referenceUV_restoreCoefficient T (U u.card hu β w side (r+1))]
            let kinetic :=
              ∑ ω : ℤˣ, ∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ 2
                (fun i => packet7C3RetainedPositionProbe c L T a
                  (decide (ω = 1), i = 0) (y (.inl i))))
                ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ ω)]
            HasSum (fun r : ℕ => (1+z)⁻¹ ^ (u.card/2) *
              (ordinary r - if r = 0 then kinetic else 0)) ((basis _).coord u J)) ∧
          (1 ≤ ρ →
            let V := nativeCenteredZeroMeasure z coupling (fun f hf β r => U f hf β w side r) μ
            let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (V l)
            (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) ≤
              ENNReal.ofReal (C * ‖g‖) ∧
            (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) ∧
            (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J))) := by
  classical
  intro K Side hpos
  have hl : 0 < s.val / (4 * (1+b*s.val)) :=
    div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hK : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨ku, hku, hCoord⟩ :=
    nativeCenteredZeroInput_coord_hasSum_withCutoffLimits K isCompact_Icc hK
  obtain ⟨Ck, kk, hCk, hkk, hKin⟩ := nativeCenteredC3KineticCoefficient_weightedMass nativeUVC3Parameters
  obtain ⟨dz, Cz, hdz, hCz, hz⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨dv, hdv, hVac⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hK
  let κ := min (ku/2) kk
  have hs : 0 < s.val^2 := by positivity [s.property]
  have hκ : 0 < κ := lt_min (by positivity) hkk
  have hκu : 2*κ ≤ ku := by linarith [min_le_left (ku/2) kk]
  have hκk : κ ≤ kk := min_le_right _ _
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨du, hdu, Cu, hCu, U, Uplane, hNeutral, hCut, hplane, hU, hPair⟩ := hCoord (2*ρ) (by positivity)
  let d := min (min du dv * s.val^2) dz
  let C := Cu/s.val^2 + 8*ρ^2*Ck*Cz
  refine ⟨d, C, lt_min (mul_pos (lt_min hdu hdv) hs) hdz,
    by dsimp [C]; positivity, U, Uplane, hNeutral, hCut, hplane, ?_⟩
  intro i g hg G Q c v z coupling a
  refine ⟨fun ω => tendsto_nativeCenteredC3KineticCoefficient_variation Q v 0 z a ω, ?_⟩
  intro L hL hSide T side w μ J mass kinMass
  have hv : 0 < v := hK w.property
  have hT : 0 < T := zero_lt_one.trans_le hSide
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz i g (hg.trans_le (min_le_right _ _))
  have hcoupling : ‖coupling‖ ≤ ‖g‖ / s.val^2 := norm_selected_div_discriminant_le P i g
  have hcouplingSmall : ‖coupling‖ < min du dv :=
    hcoupling.trans_lt ((div_lt_iff₀ hs).mpr (hg.trans_le (min_le_left _ _)))
  have hcouplingd : ‖coupling‖ < du := hcouplingSmall.trans_le (min_le_left _ _)
  have hOrd := hU w side coupling hcouplingd
  have hOrd' : (∑' f, ENNReal.ofReal (ρ^f) * mass f) ≤
      ENNReal.ofReal ((Cu/s.val^2) * ‖g‖) := by
    refine le_trans ?_ (hOrd.trans (ENNReal.ofReal_le_ofReal ?_))
    · apply ENNReal.tsum_le_tsum
      intro f
      by_cases hf : 2 ≤ f
      · letI slotsNonempty : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
        simp only [mass, dite_eq_left hf, enorm_mul, ← ENNReal.tsum_mul_left, ← mul_assoc]
        apply ENNReal.tsum_le_tsum
        intro r
        rw [show ‖coupling^(r+1)‖ₑ = ENNReal.ofReal (‖coupling‖^(r+1)) by rw [← ofReal_norm, norm_pow]]
        exact mul_le_mul'
          (mul_le_mul' (degreeWeight_pay_division hρ hz₂ f) le_rfl)
          (Finset.sum_le_sum fun β _ => lintegral_mono (steinerWeight_le_nativeWeight T hκ.le hκu))
      · simp [mass, hf]
    · calc
        Cu * ‖coupling‖ ≤ Cu * (‖g‖ / s.val^2) := mul_le_mul_of_nonneg_left hcoupling hCu.le
        _ = _ := by ring
  have hκmass (ω : ℤˣ) : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(μ ω).variation)
      ≤ ENNReal.ofReal (2*Ck*Cz*‖g‖) := by
    refine (lintegral_mono (kineticSteinerWeight_le T hκ.le hκk)).trans ?_
    have H := hKin Q rfl v T hv hT 0 z ω
    simp only [pow_zero, div_one] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_left hz₁ hCk.le]
  have hkin' : ENNReal.ofReal (ρ^2) * kinMass ≤ ENNReal.ofReal ((8*ρ^2*Ck*Cz)*‖g‖) := by
    have hr : ‖(1+z)⁻¹‖ₑ ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (inverseRatio_norm_le_two hz₂)
    have hcard : Fintype.card ℤˣ = 2 := by decide
    calc
      _ ≤ ENNReal.ofReal (ρ^2) * (ENNReal.ofReal 2 *
          ∑ _ : ℤˣ, ENNReal.ofReal (2*Ck*Cz*‖g‖)) := by
        exact mul_le_mul' le_rfl (mul_le_mul' hr (Finset.sum_le_sum fun ω _ => hκmass ω))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, hcard, two_nsmul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg ρ)]
        congr 1
        ring
  have hUV : ∀ᶠ N : ℤ in atTop, scalarPart
      (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0 := by
    obtain ⟨hwidth, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
    filter_upwards [eventually_ge_atTop (k+2)] with N hN
    let M := (N-k-1).toNat
    have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
    have hM' : 1 ≤ M := by omega
    have he : N = (M : ℤ)+k+1 := by omega
    rw [he, packet7C3WardUVVacuum_eq_transported G L hL k hwidth hk top M hM' (htop L hL M) g]
    exact hVac w T hT hSide top M coupling (hcouplingSmall.le.trans (min_le_right _ _))
  have hbudget : (∑' f, ENNReal.ofReal (ρ^f) * mass f) + ENNReal.ofReal (ρ^2) * kinMass ≤
      ENNReal.ofReal (C * ‖g‖) := by
    refine (add_le_add hOrd' hkin').trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [C]
    ring
  have hpaired := hPair G w.property L hL hSide g hcouplingd
  refine ⟨hz₃, hUV, hbudget, hpaired, ?_⟩
  intro hρ₁ V B
  let U₀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) := fun r => U f hf β w side r
  have hmassV : (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) ≤
      ENNReal.ofReal (C * ‖g‖) := by
    refine (nativeCenteredZeroMeasure_mass_le z coupling U₀ μ ρ).trans ?_
    refine (add_le_add ?_ ?_).trans hbudget
    · apply ENNReal.tsum_le_tsum
      intro f
      refine mul_le_mul' le_rfl ?_
      dsimp only [mass]
      split_ifs with hf
      · letI slotsNonempty : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
        apply ENNReal.tsum_le_tsum
        intro r
        apply mul_le_mul' le_rfl
        exact Finset.sum_le_sum fun β _ => by
          rw [← lintegral_one]
          exact lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ.le)
      · exact le_rfl
    · refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      exact Finset.sum_le_sum fun ω _ => by
        rw [← lintegral_one]
        exact lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ.le)
  have hmassV₀ : (∑' l, (V l).variation univ) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans_lt (hmassV.trans_lt ENNReal.ofReal_lt_top)
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ₁)
  have hFinite (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (U₀ f hf β (r+1)).variation := by
    letI slotsNonempty : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
    let e : ℂ := (du/2 : ℝ)
    have he : ‖e‖ = du/2 := Complex.norm_of_nonneg (by positivity)
    have HE := hU w side e (he.trans_lt (by linarith))
    let D (n : ℕ) := ENNReal.ofReal ((2*ρ)^n)
    let q (r : ℕ) := ENNReal.ofReal (‖e‖^(r+1))
    let I (f : ℕ) (r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑ β, ∫⁻ y, nativeUVWeight ku (referenceUV_toSquareTorus T ∘ y) ∂(U₀ f hf β r).variation
      else 0
    have hI : (U₀ f hf β (r+1)).variation univ ≤ I f (r+1) := by
      rw [show I f (r+1) = ∑ β, ∫⁻ y,
        nativeUVWeight ku (referenceUV_toSquareTorus T ∘ y) ∂(U₀ f hf β (r+1)).variation by
        simp only [I, dite_eq_left hf]]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ β))
      rw [← lintegral_one]
      exact lintegral_mono fun y => nativeUVWeight_one_le ku hku.le _
    have hbound : (D f * q r) * (U₀ f hf β (r+1)).variation univ < ⊤ := by
      rw [mul_assoc]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hI)).trans_lt ?_
      refine (mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun l => q l * I f (l+1)) r)).trans_lt ?_
      exact (ENNReal.le_tsum (f := fun f => D f * ∑' l, q l * I f (l+1)) f).trans_lt
        (HE.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨lt_top_iff_ne_top.mpr fun heq => ?_⟩
    have hD : D f ≠ 0 := (ENNReal.ofReal_pos.mpr
      (show 0 < (2*ρ)^f by positivity)).ne'
    have hq : q r ≠ 0 := (ENNReal.ofReal_pos.mpr
      (show 0 < ‖e‖^(r+1) by rw [he]; positivity)).ne'
    rw [heq, ENNReal.mul_top (mul_ne_zero hD hq)] at hbound
    exact lt_irrefl _ hbound
  haveI ordinaryFinite (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (U₀ f hf β (r+1)).variation := hFinite f hf β r
  haveI kineticFinite (ω : ℤˣ) : IsFiniteMeasure (μ ω).variation :=
    pinnedKineticCoefficient_finite _ _ _
  have hSeries (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card ∧ Even u.card) :
      HasSum (fun r => (basis _).coord u (nativeCenteredZeroPairedOrder c L T a z coupling U₀ μ r))
        ((basis _).coord u J) := by
    refine (hpaired u hu.1).congr_fun fun r => ?_
    exact nativeCenteredZeroPairedOrder_coord c L T a z coupling U₀ μ r u hu.1
  have hOff := centeredLocalizedInput_off_even_positive G g L hUV
  refine ⟨hmassV, ?_⟩
  exact nativeCenteredZeroMeasure_hasSum_of_orders c L T a z coupling U₀ μ J hmassV₀ hSeries hOff

private theorem selectedCenteredZeroInput_weightedMeasureLimit_withCutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ ≥ (1 : ℝ), ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
      let hd := hq.choose_spec.2
      let hC := hd.choose_spec.2
      let sampled := hC.choose_spec.2.choose
      let width : Icc (s.val / (4 * (1 + b*s.val))) (1/2 : ℝ) :=
        ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
      let orders := fun f hf β r => sampled f 0 hf Fin.elim0 β width r
      let kin := fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
          nativeCenteredKineticPositions
      let v₀ := nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) orders kin
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (V = v₀ ∧ ∃ Vorders : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
            VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
          V = nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) Vorders kin ∧
          ∀ f hf β, OrdinaryUVSeedOrderLimits t (half_pos (packet7Radius_pos D))
            f hf β (Vorders f hf β) (orders f hf β)) ∧
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let J := rescaleEven (1+z)⁻¹
            (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
              nativeCenteredKinetic Q c L 0 z)
          let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U L l)
          (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (U L l).variation univ) ≤
            ENNReal.ofReal (C * ‖g‖) ∧
          (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J))) ∧
        (∀ (L : ℝ) (hSide : 1 ≤ t*L),
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          ∀ l,
          ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l).variation) ≤
            ENNReal.ofReal (C*‖g‖) * match l with
              | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
              | .inr _ => 1) := by
  classical
  obtain ⟨κ, hκ, hSigned⟩ := selectedCenteredZeroInput_signedBudget_withCutoffLimits P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  have hρle : ρ ≤ 24*ρ := by linarith
  have hρBig : 1 ≤ 24*ρ := hρ.trans hρle
  obtain ⟨d,C,hd,hC,U,Uplane,_,hCut,hPlane,hU⟩ := hSigned (24*ρ) (zero_lt_one.trans_le hρBig)
  obtain ⟨dz,Cz,hdz,hCz,hGuard⟩ := selectedNativeUV_kinetic_le P
  let δ := min d dz/4
  have hδ : 0 < δ := div_pos (lt_min hd hdz) (by norm_num)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro i g hg D Q c t z a hq hdS hCS sampled width orders kin v₀
  have hδU : 2*δ < d := by
    dsimp only [δ]
    linarith [min_le_left d dz]
  have hδZ : 2*δ < dz := by
    dsimp only [δ]
    linarith [min_le_right d dz]
  have hgU : ‖g‖ < d := hg.trans (by linarith)
  have hgZ : ‖g‖ < dz := hg.trans (by linarith)
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let Side := {T : ℝ // 1 ≤ T}
  let γ := g / (Q.discriminant : ℂ)
  let μ (L : ℝ) := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z a
  let μplane (ω : ℤˣ) :=
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
      nativeCenteredKineticPositions
  let Ut (L : ℝ) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    if h : 1 ≤ t*L then U f hf β width ⟨t*L,h⟩ r else 0
  let Kt (L : ℝ) (w : ℤˣ) := if 1 ≤ t*L then μ L w else 0
  let A (L : ℝ) := nativeCenteredZeroMeasure z γ (Ut L) (Kt L)
  let V := nativeCenteredZeroMeasure z γ (fun f hf β r => Uplane f hf β width r) μplane
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have htL : Tendsto (fun L : ℝ => t*L) atTop atTop := tendsto_id.const_mul_atTop ht
  let Vorders := fun f hf β r => Uplane f hf β width r
  have hOrders (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) :
      OrdinaryUVSeedOrderLimits t ht f hf β (Vorders f hf β) (orders f hf β) := by
    obtain ⟨W, B, δ, hB, hδ, hW, hP, _⟩ :=
      (hCS.choose_spec.2.choose_spec.1) f 0 hf Fin.elim0 β
    refine ⟨U f hf β width, W width, ?_, ?_⟩
    · intro T top r hT
      exact ⟨hCut f hf β width T top r,
        packet7C3Seed_orderCutoff_tendsto_of_geometric (W width T) _
          hδ hB (hW width T top) r⟩
    · intro r
      exact ⟨ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
          (hPlane f hf β r ε hε).mono fun _ h => h width,
        ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
          (hP r ε hε).mono fun _ h => h width⟩
  have hPlaneOrders : Vorders = orders := by
    funext f hf β r
    exact ordinaryUVSeedOrderLimits_eq (hOrders f hf β) r
  have hSeedEq : V = v₀ := by
    change nativeCenteredZeroMeasure z γ Vorders kin = nativeCenteredZeroMeasure z γ orders kin
    rw [hPlaneOrders]
  have hAu (L : ℝ) (h : 1 ≤ t*L) :
      A L = nativeCenteredZeroMeasure z γ (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ L) := by
    simp only [A, Ut, Kt, dite_eq_left h, ite_eq_left h]
  have hA (L : ℝ) (l : NativeCenteredZeroIndex) : IsFiniteMeasure (A L l).variation := by
    by_cases h : 1 ≤ t*L
    · have hL := pos_of_mul_pos_right (zero_lt_one.trans_le h) ht.le
      have hm := (((hU i g hgU).2 L hL h).2.2.2.2 hρBig).1
      change (∑' l, ENNReal.ofReal ((24*ρ)^(nativeCenteredZeroDegree l)) *
        (nativeCenteredZeroMeasure z γ (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ L) l).variation univ) ≤
        ENNReal.ofReal (C * ‖g‖) at hm
      rw [← hAu L h] at hm
      have hl := (ENNReal.le_tsum
        (f := fun l => ENNReal.ofReal ((24*ρ)^(nativeCenteredZeroDegree l)) * (A L l).variation univ) l)
        |>.trans hm
      have hweight : 1 ≤ ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρBig)
      exact ⟨((le_mul_of_one_le_left' hweight).trans hl).trans_lt ENNReal.ofReal_lt_top⟩
    · have he : A L l = 0 := by
        cases l <;> simp only [A, Ut, Kt, nativeCenteredZeroMeasure, dite_eq_right h, ite_eq_right h,
          smul_zero] <;> rfl
      rw [he, VectorMeasure.variation_zero]
      infer_instance
  have hlim (l : NativeCenteredZeroIndex) :
      Tendsto (fun L => VectorMeasure.etvDist (A L l) (V l)) atTop (𝓝 0) := by
    refine tendsto_centeredZeroMeasure_of_orders z γ Ut _ Kt μplane (fun f hf β r => ?_) (fun w => ?_) l
    · exact tendsto_c3_side_variation t ht (fun T => U f hf β width T r) (Uplane f hf β width r)
        (fun ε hε => (hPlane f hf β r ε hε).mono fun T hT => hT width)
    · refine (((hU i g hgU).1 w).2.comp htL).congr' ?_
      filter_upwards [htL.eventually_ge_atTop 1] with L hL
      simp only [Kt, ite_eq_left hL, Function.comp_apply, μ]
      rfl
  have hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation :=
    centeredMeasure_limit_finite (fun L => A L l) (V l) (fun L => hA L l) (hlim l)
  have hWeight (l : NativeCenteredZeroIndex) : ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) ≤
      ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hρ) hρle _)
  have hMass (L : ℝ) (h : 1 ≤ t*L) :
      (∑' l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) * (A L l).variation univ) ≤
        ENNReal.ofReal (C*‖g‖) := by
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le h) ht.le
    have hv := (((hU i g hgU).2 L hL h).2.2.2.2 hρBig).1
    rw [hAu L h]
    exact (ENNReal.tsum_le_tsum fun l => mul_le_mul' (hWeight l) le_rfl).trans hv
  refine ⟨A,V,⟨hSeedEq, Vorders, rfl, hOrders⟩,hA,hV,hlim,?_,?_⟩
  · intro L hL hSide
    have h := ((hU i g hgU).2 L hL hSide).2.2.2.2 hρBig
    refine ⟨hMass L hSide, ?_⟩
    simpa only [hAu L hSide] using h.2
  · intro L hSide l
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le hSide) ht.le
    let g₀ : ℂ := (2*δ : ℝ)
    let z₀ := nativeStepRatio D g₀ 0
    let γ₀ := g₀ / (Q.discriminant : ℂ)
    let U₀ := Ut L
    let K₀ := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z₀ a
    have hn : ‖g₀‖ = 2*δ := Complex.norm_of_nonneg (by positivity)
    have hg₀U : ‖g₀‖ < d := hn ▸ hδU
    have hg₀Z : ‖g₀‖ < dz := hn ▸ hδZ
    have hDisc : (Q.discriminant : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Q.discriminant_pos'.ne'
    have hg₀ : g₀ ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
    have hγ₀ : γ₀ ≠ 0 := div_ne_zero hg₀ hDisc
    have hγ : ‖γ‖ ≤ ‖γ₀‖/2 := by
      simp only [γ, γ₀, norm_div, hn]
      have he : 2*δ / ‖(Q.discriminant : ℂ)‖ / 2 = δ / ‖(Q.discriminant : ℂ)‖ := by ring
      rw [he]
      exact div_le_div_of_nonneg_right hg.le (norm_nonneg _)
    have hfactor : C * ‖g₀‖ * (‖γ‖/‖γ₀‖) = C*‖g‖ := by
      simp only [γ, γ₀, norm_div]
      rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hDisc)]
      field_simp [norm_ne_zero_iff.mpr hg₀]
    letI positive : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
    have h₀sum : (∑' l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
        ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l).variation)) ≤ ENNReal.ofReal (C*‖g₀‖) := by
      simpa only [U₀, Ut, dite_eq_left hSide, z₀, γ₀, K₀] using
        (nativeCenteredZeroMeasure_steinerMass_le (t*L) κ z₀ γ₀
          (fun f hf β r => U f hf β width ⟨t*L,hSide⟩ r) K₀ (24*ρ)).trans
            (((hU i g₀ hg₀U).2 L hL hSide).2.2.1)
    have h₀ (k : NativeCenteredZeroIndex) :
        ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree k) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
            ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ k).variation) ≤ ENNReal.ofReal (C*‖g₀‖) :=
      (ENNReal.le_tsum (f := fun l => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
        ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l).variation)) k).trans h₀sum
    have hAsum : (∑' l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A L l).variation)) ≤ ENNReal.ofReal (C*‖g‖) := by
      rw [hAu L hSide]
      exact (nativeCenteredZeroMeasure_steinerMass_le (t*L) κ z γ
        (fun f hf β r => U f hf β width ⟨t*L,hSide⟩ r) (μ L) (24*ρ)).trans
          (((hU i g hgU).2 L hL hSide).2.2.1)
    have h (k : NativeCenteredZeroIndex) :
        ENNReal.ofReal (ρ^nativeCenteredZeroDegree k) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A L k).variation) ≤
            ENNReal.ofReal (C*‖g₀‖*(‖γ‖/‖γ₀‖)) := by
      rw [hfactor]
      exact (mul_le_mul' (hWeight k) le_rfl).trans ((ENNReal.le_tsum
        (f := fun l => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A L l).variation)) k).trans hAsum)
    have he := nativeCenteredZeroMeasure_weightedEnvelope_of_comparison
      (hGuard i g hgZ).2.1 (hGuard i g₀ hg₀Z).2.1 hγ₀ hγ U₀ (Kt L) K₀
      (t*L) κ ρ (C*‖g₀‖) (zero_le_one.trans hρ) (by positivity) h₀ h l
    rw [hfactor] at he
    exact he

private theorem selectedPositionOrdinaryZeroSeed_maskedReads_and_mass_withCutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ ≥ (1 : ℝ), ∃ d C L₀ : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
      let hd := hq.choose_spec.2
      let hC := hd.choose_spec.2
      let sampled := hC.choose_spec.2.choose
      let width : Icc (s.val / (4 * (1 + b*s.val))) (1/2 : ℝ) :=
        ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
      let orders := fun f hf β r => sampled f 0 hf Fin.elim0 β width r
      let kin := fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
          nativeCenteredKineticPositions
      let v₀ := nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) orders kin
      ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 0 ≠ 0 ∧
      (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      (∀ L > 0, 1 ≤ t*L → ((0 : ℤ),(0 : ℤ)) ∈ irModes c L →
        nativeReceivingVacuum D g L 0 ≠ 0) ∧
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (V = v₀ ∧ ∃ Vorders : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
            VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
          V = nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) Vorders kin ∧
          ∀ f hf β, OrdinaryUVSeedOrderLimits t (half_pos (packet7Radius_pos D))
            f hf β (Vorders f hf β) (orders f hf β)) ∧
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        Tendsto (fun L : ℝ => if hSide : 1 ≤ t*L then
          haveI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          ∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L l - V l).variation)
          else 0) atTop (𝓝 0) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let X := gmt20NativeShellInput Q c L z
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
            (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
            HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a
              (nativeCenteredZeroColors l) (fun _ => []) (U L l))) (read X)) ∧
        (∀ (L : ℝ) (hSide : 1 ≤ t*L),
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l).variation)) ≤
              ENNReal.ofReal (C*‖g‖)) ∧
        (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation)) ≤ ENNReal.ofReal (C*‖g‖) := by
  obtain ⟨κ, hκ, hMeasure⟩ := selectedCenteredZeroInput_weightedMeasureLimit_withCutoffLimits P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d₀,_,_,L₀,hd₀,_,_,HGuard⟩ := selectedCenteredZero_planeInputMass P ρ hρ
  obtain ⟨d,C,hd,hC,H⟩ := hMeasure ρ hρ
  refine ⟨min d₀ d,6*C,L₀,lt_min hd₀ hd,by positivity,?_⟩
  intro i g hg D Q c t z a hq hdS hCS sampled width orders kin v₀
  obtain ⟨hz, hDiv, hUV, hVac, _⟩ := HGuard i g (hg.trans_le (min_le_left _ _))
  obtain ⟨U,V,hIdentification,hU,hV,hlim,hreads,henvelope⟩ := H i g (hg.trans_le (min_le_right _ _))
  let e (l : NativeCenteredZeroIndex) := match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let M (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * e l
  let price (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^nativeCenteredZeroDegree l)
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hM : (∑' l, M l) ≤ ENNReal.ofReal (6*C*‖g‖) := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hnonempty (l : NativeCenteredZeroIndex) :
      Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := by
    have hh : 0 < nativeCenteredZeroDegree l := by
      cases l with
      | inl k => exact zero_lt_two.trans_le k.1.property.1
      | inr w => exact Nat.zero_lt_succ 1
    exact ⟨.inl ⟨0,hh⟩⟩
  have hplane (l : NativeCenteredZeroIndex) : price l *
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation) ≤ M l := by
    letI := hnonempty l
    exact receivingPlane_steinerMass_le_of_tendsto ht hκ.le (fun L => U L l) (V l) (hlim l)
      _ _ ENNReal.ofReal_ne_top (fun L hL => henvelope L hL l)
  refine ⟨hz,hDiv,hUV,hVac,U,V,hIdentification,hU,hV,hlim,?_,?_,?_,(ENNReal.tsum_le_tsum hplane).trans hM⟩
  · let W (L : ℝ) (l : NativeCenteredZeroIndex) :=
      if hSide : 1 ≤ t*L then
        haveI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L l - V l).variation
      else 0
    have hstrong (l : NativeCenteredZeroIndex) (L : ℝ) (hSide : 1 ≤ t*L) :
        letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
        price l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
          ∂(U L l - V l).variation) ≤ M l + M l := by
      letI := hnonempty l
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
      let S := referenceUV_torusSteinerWeight (I := Fin (nativeCenteredZeroDegree l) ⊕ Fin 0)
        (t*L) κ
      calc
        _ ≤ price l * (∫⁻ x, S x ∂((U L l).variation + (V l).variation)) :=
          mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
        _ = price l * (∫⁻ x, S x ∂(U L l).variation) +
            price l * (∫⁻ x, S x ∂(V l).variation) := by rw [lintegral_add_measure, mul_add]
        _ ≤ _ := add_le_add (henvelope L hSide l) ((mul_le_mul' le_rfl
          (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (t*L) κ hκ.le))).trans
            (hplane l))
    have hsum : (∑' l, (M l + M l)) < ⊤ := by
      rw [ENNReal.tsum_add]
      exact ENNReal.add_lt_top.mpr ⟨hM.trans_lt ENNReal.ofReal_lt_top, hM.trans_lt ENNReal.ofReal_lt_top⟩
    have hw (L : ℝ) (l : NativeCenteredZeroIndex) : price l * W L l ≤ M l + M l := by
      unfold W
      split
      · rename_i hSide
        apply le_trans (mul_le_mul' le_rfl (lintegral_mono ?_)) (hstrong l L hSide)
        intro x
        unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
          referenceUV_steinerWeight
        apply ENNReal.ofReal_le_ofReal
        gcongr
        · letI := hnonempty l
          exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
        · linarith
      · simp
    have hW (l : NativeCenteredZeroIndex) : Tendsto (fun L => W L l) atTop (𝓝 0) := by
      letI := hnonempty l
      have hprice : 1 ≤ price l := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
      exact steinerVariation_half_tendsto ht hκ (fun L => U L l) (V l) (hlim l)
        (M l + M l) (ne_top_of_le_ne_top hsum.ne (ENNReal.le_tsum (f := fun k => M k + M k) l)) (fun L hL =>
          (le_mul_of_one_le_left' hprice).trans (hstrong l L hL))
    refine (tendsto_massSum_zero_of_envelope (fun L l => price l * W L l)
      (fun l => M l + M l) hsum (Eventually.of_forall hw) (fun l => by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hW l) (a := price l)
          (Or.inr ENNReal.ofReal_ne_top))).congr fun L => ?_
    by_cases hL : 1 ≤ t*L <;> simp [W, hL, price]
  ·
    intro L hL hSide T X read hread
    letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    let row l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U L l)
    have hsum := nativeReceiving_hasSum_of_coordinateReconstruction c L 0 X J row row
      (ordinaryZeroSeed_projection_eq D g L) (fun _ => rfl) (hreads L hL hSide).2.2 read hread
    rw [hread] at hsum
    simpa only [nativeOrdinaryPairedJetWord_nil, row] using hsum
  · intro L hL
    exact (ENNReal.tsum_le_tsum (henvelope L hL)).trans hM

/-- The prepared native seed admits one spatial ceiling before the
degree weight is chosen. -/
theorem selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits_withFixedSpatialCeiling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ ρ : ℝ, 1 ≤ ρ →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      let base := nativePositionOrdinaryTrackSeedLabels
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c / 2 * L
      let Q := packet7C3Parameters D
      let t := c / 2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
      let hd := hq.choose_spec.2
      let hC := hd.choose_spec.2
      let sampled := hC.choose_spec.2.choose
      let width : Icc (s.val / (4 * (1 + b*s.val))) (1/2 : ℝ) :=
        ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
      let orders := fun f hf β r => sampled f 0 hf Fin.elim0 β width r
      let kin := fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
          nativeCenteredKineticPositions
      let v₀ := nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) orders kin
      ∃ (U : ℝ → NativePositionWords base.2) (V : NativePositionWords base.2),
        (V 0 = v₀ ∧ ∃ Vorders : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
            VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
          V 0 = nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) Vorders kin ∧
          ∀ f hf β, OrdinaryUVSeedOrderLimits t (lt_of_lt_of_le (by positivity [s.property, P.hb]) width.property.1)
            f hf β (Vorders f hf β) (orders f hf β)) ∧
        Packet7R1LatticeReceivingRows D id (nativePositionTorusTrackRow base D)
          (fun j L m => if m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0 else 0) 0 U ∧
        (∀ᶠ L : ℝ in atTop,
          nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (U L 0) ≤
            ENNReal.ofReal (C * ‖g‖)) ∧
        (nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (V 0) ≤
            ENNReal.ofReal (C * ‖g‖)) ∧
        Tendsto (fun L : ℝ => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
          (base.2.directions 0) (U L 0 - V 0)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hSeed⟩ := selectedPositionOrdinaryZeroSeed_maskedReads_and_mass_withCutoffLimits P
  refine ⟨K/2,half_pos hK,?_⟩
  intro ρ hρ
  obtain ⟨d,C,_,hd,hC,hs⟩ := hSeed ρ hρ
  refine ⟨d,C,hd,hC,?_⟩
  intro i g hg κ hκ hκK base D c T Q t z a hq hdS hCS sampled width orders kin v₀
  obtain ⟨_,_,_,_,u,v,hIdentification,_,_,_,hcompare,hread,hmass,hplane⟩ := hs i g hg
  let U (L : ℝ) : NativePositionWords base.2 := Fin.cases (u L) (fun _ e => PEmpty.elim e)
  let V : NativePositionWords base.2 := Fin.cases v (fun _ e => PEmpty.elim e)
  have ht : 0 < c / 2 := (packet7C3_selectedTopCarrier D).1
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L := by
    filter_upwards [eventually_ge_atTop (1 / (c / 2))] with L hL
    exact (div_le_iff₀ ht).mp hL |>.trans_eq (mul_comm _ _)
  have hweight (l : NativeCenteredZeroIndex) {L : ℝ} [Fact (0 < T L)] {a a' : ℝ} (ha : a ≤ a')
      (x : (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight (T L) a x ≤ referenceUV_torusSteinerWeight (T L) a' x := by
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
    have hl : 0 < nativeCenteredZeroDegree l := base.2.positive 0 l
    have : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := ⟨.inl ⟨0, hl⟩⟩
    exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
  refine ⟨U,V,hIdentification,?_,?_,?_,?_⟩
  · filter_upwards [hSide] with L hL hT m read hmask
    refine Fin.cases (motive := fun m => HasSum
      (fun l => read (nativePositionTorusTrackRow base D 0 L hT m (U L) l)) (read (nativeReceivingLowModeProjection c L
      (id 0) (if m = 0 then nativePositionTorusTrackTarget D g 1 0 0 L 0 else 0)))) ?_ ?_ m
    · have hpos : 0 < L := (mul_pos_iff_of_pos_left ht).mp hT
      rw [ite_eq_left rfl, hmask]
      exact hread L hpos hL read hmask
    · intro k
      have hk : Fin.succ k ≠ (0 : Fin 2) := Fin.succ_ne_zero k
      simp only [ite_eq_right hk, map_zero]
      change HasSum (fun l : PEmpty => _) 0
      exact hasSum_empty (β := PEmpty)
  · filter_upwards [hSide] with L hL
    have hT : 0 < T L := zero_lt_one.trans_le hL
    let : Fact (0 < T L) := ⟨hT⟩
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT, nativeJetFamilyMass, nativeJetMass,
      Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
    exact (ENNReal.tsum_le_tsum fun l =>
      mul_le_mul' le_rfl (lintegral_mono (hweight l (hκK.trans (by linarith))))).trans (hmass L hL)
  · simp only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans hplane
    have : Nonempty (Fin (base.2.degree 0 l) ⊕ Fin (0 : Fin 2).val) :=
      ⟨.inl ⟨0, base.2.positive 0 l⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        referencePlanar_steinerWeight_mono_parameter K κ (hκK.trans (by linarith)) x)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompare
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hSide] with L hL
    have hT : 0 < T L := zero_lt_one.trans_le hL
    let : Fact (0 < T L) := ⟨hT⟩
    have hSide' : 1 ≤ packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L := hL
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT, dite_eq_left hSide', nativeJetFamilyMass,
      nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
    exact ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl (lintegral_mono (hweight l hκK))

/-- The prepared ordinary seed gives the initial receiving rows, finite
mass and comparison at a common spatial weight on the recursive labels.
The ordinary plane sector equals the explicit centered sampled endpoint.
Both signed order families converge to the same pinned cutoff coefficients. -/
theorem selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      let base := nativePositionOrdinaryTrackSeedLabels
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c / 2 * L
      let Q := packet7C3Parameters D
      let t := c / 2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
      let hd := hq.choose_spec.2
      let hC := hd.choose_spec.2
      let sampled := hC.choose_spec.2.choose
      let width : Icc (s.val / (4 * (1 + b*s.val))) (1/2 : ℝ) :=
        ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
      let orders := fun f hf β r => sampled f 0 hf Fin.elim0 β width r
      let kin := fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
          nativeCenteredKineticPositions
      let v₀ := nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) orders kin
      ∃ (U : ℝ → NativePositionWords base.2) (V : NativePositionWords base.2),
        (V 0 = v₀ ∧ ∃ Vorders : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
            VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
          V 0 = nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) Vorders kin ∧
          ∀ f hf β, OrdinaryUVSeedOrderLimits t (lt_of_lt_of_le (by positivity [s.property, P.hb]) width.property.1)
            f hf β (Vorders f hf β) (orders f hf β)) ∧
        Packet7R1LatticeReceivingRows D id (nativePositionTorusTrackRow base D)
          (fun j L m => if m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0 else 0) 0 U ∧
        (∀ᶠ L : ℝ in atTop,
          nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (U L 0) ≤
            ENNReal.ofReal (C * ‖g‖)) ∧
        (nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (V 0) ≤
            ENNReal.ofReal (C * ‖g‖)) ∧
        Tendsto (fun L : ℝ => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
          (base.2.directions 0) (U L 0 - V 0)) atTop (𝓝 0) := by
  obtain ⟨κ₀,hκ₀,H⟩ := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits_withFixedSpatialCeiling P
  obtain ⟨d,C,hd,hC,h⟩ := H ρ hρ
  exact ⟨d,C,κ₀,hd,hC,hκ₀,h⟩

end TiltedIsing.Impl.Reference.Packet7R1
