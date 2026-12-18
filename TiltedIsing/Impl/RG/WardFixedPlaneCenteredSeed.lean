-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneSelectedOrders
public import TiltedIsing.Impl.RG.WardFixedPlaneTopFromPositiveOrders
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import all TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionOrdinarySeedNeutral
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral

/-! # Selected centered seed with the quantitative fixed-plane defect -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- The receiving rows and signed initial defect use one centered torus
seed and the same neutral plane seed at every period. -/
theorem selectedWardFixedPlane_centeredSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ > 0, ∃ d > 0, ∃ J > 0, ∃ w > 0,
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let T (L : ℝ) := t*L
      let base := nativePositionOrdinaryTrackSeedLabels
      let Q := packet7C3Parameters D
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Kplane (ω : ℤˣ) :=
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
          nativeCenteredKineticPositions
      ∃ u : ℝ → NativePositionWords base.2, ∃ v : NativePositionWords base.2,
      (v 0 = nativeCenteredZeroMeasure z (g / (Q.discriminant : ℂ)) (selectedOrdinaryUVOrders P i) Kplane) ∧
      (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ v 0 l = 0) ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ hSide : 1 ≤ T L,
      letI : Fact (0 < T L) := ⟨zero_lt_one.trans_le hSide⟩
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ Y, read (mask Y) = read Y) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L Fact.out 0 (u L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) ∧
      (∀ᶠ N : ℤ in atTop, scalarPart
        (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (u L 0-v 0) ≤
        ENNReal.ofReal (J*‖g‖*Real.exp (-w*√L)) := by
  classical
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨_, _, Hs⟩ := selectedCenteredZeroInput_signedBudget_withCutoffLimits P
  obtain ⟨ds, _, hds, _, U, _, _, hCut, _, hSigned⟩ := Hs ρ hρ₀
  obtain ⟨κ₀,hκ₀,Horders⟩ := selectedWardFixedPlane_orders_le P ρ hρ₀
  obtain ⟨d₀,κ₁,J₀,w₀,hd₀,hκ₁,hJ₀,hw₀,Htop⟩ := selectedWardFixedPlane_topMass_of_positiveOrders P
  refine ⟨min κ₀ κ₁,lt_min hκ₀ hκ₁,?_⟩
  -- Choose the constants of the cutoff estimate at the maximal allowed weight.
  let k := min κ₀ κ₁
  have hk : 0 < k := lt_min hκ₀ hκ₁
  obtain ⟨d,hd,J,hJ,w,hw,Horders⟩ := Horders k hk.le (min_le_left _ _)
  refine ⟨min ds (min d d₀),lt_min hds (lt_min hd hd₀),J+J₀*ρ^2,by positivity,
    min w w₀,lt_min hw hw₀,?_⟩
  intro κ hκ hκ' i g hg D c t T base Q z a Kplane
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2 : ℝ)
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let γ := g / (Q.discriminant : ℂ)
  let Ktor (L : ℝ) := nativeCenteredC3KineticCoefficient Q t (T L) 0 z a
  let V := selectedOrdinaryUVOrders P i
  let orders (L : ℝ) (hSide : 1 ≤ T L) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) :=
    U f hf β width ⟨T L, hSide⟩
  let u (L : ℝ) : NativePositionWords base.2 :=
    if hSide : 1 ≤ T L then
      Fin.cases (nativeCenteredZeroMeasure z γ (orders L hSide) (Ktor L)) (fun _ l => PEmpty.elim l)
    else 0
  let v : NativePositionWords base.2 :=
    Fin.cases (nativeCenteredZeroMeasure z γ V Kplane) (fun _ l => PEmpty.elim l)
  refine ⟨u,v,rfl,?_,?_⟩
  · apply nativeCenteredZeroMeasure_neutral_of_chiralitySupport D z γ V Kplane
    intro f hf β r hr ω hω
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact selectedOrdinaryUVOrders_succ_eq_zero_of_chirality P i f hf β r ω hω
  intro L hL hL₁ hSide
  let hT := zero_lt_one.trans_le hSide
  letI : Fact (0 < T L) := ⟨hT⟩
  have hs := (hSigned i g (hg.trans_le (min_le_left _ _))).2 L hL hSide
  have he (l : base.1 0) : u L 0 l = nativeCenteredZeroMeasure z γ (orders L hSide) (Ktor L) l := by
    simp only [u, dite_eq_left hSide, Fin.cases_zero]
  refine ⟨?_, hs.2.1, ?_⟩
  · intro read mask hread
    let X := gmt20NativeShellInput Q c L z (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    let row l := nativeCenteredPairedWord c L (T L) a (nativeCenteredZeroColors l)
      (nativeCenteredZeroMeasure z γ (orders L hSide) (Ktor L) l)
    have hsum := nativeReceiving_hasSum_of_coordinateReconstruction c L 0 X J row row
      (ordinaryZeroSeed_projection_eq D g L) (fun _ => rfl) ((hs.2.2.2.2 hρ).2.2) read hread
    have hr (l : base.1 0) : nativePositionTorusTrackRow base D 0 L hT 0 (u L) l = row l := by
      change nativeSuccessorPairedJetWord c L (T L) a (nativeCenteredZeroColors l)
        (fun _ => []) (u L 0 l) = row l
      rw [he l, nativeSuccessorPairedJetWord_ordinary, nativeOrdinaryPairedJetWord_nil]
    have htarget : nativePositionTorusTrackTarget D g 1 0 0 L 0 = X := rfl
    rw [htarget]
    change HasSum (fun l : base.1 0 => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
      (read (nativeReceivingLowModeProjection c L 0 X))
    rw [show (fun l : base.1 0 => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l)) =
      (fun l => read (row l)) from funext fun l => congrArg read (hr l)]
    exact hsum
  · obtain ⟨U', hU', hM⟩ := Horders i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      L hL hL₁ hSide
    have hEq : orders L hSide = U' := by
      funext f hf β r
      let C n := nativeUVC3TopCoefficient (T L) t hT (packet7C3PositionScale_pos D)
        Raw.unitTop 0 n r Fin.elim0 β (.inl ⟨0, by omega⟩)
      have hC : Tendsto (fun n => VectorMeasure.etvDist (orders L hSide f hf β r) (C n)) atTop (𝓝 0) :=
        hCut f hf β width ⟨T L,hSide⟩ Raw.unitTop r
      exact eq_of_etvDist_cutoffLimits _ _ C hC (hU' f hf β r)
    have h := Htop i g L k ρ J w (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      hL hk.le (min_le_right _ _) hJ.le hw U' V hM
    rw [← hEq] at h
    have hu : u L 0 = nativeCenteredZeroMeasure z γ (orders L hSide) (Ktor L) := funext he
    rw [hu]
    change nativeJetFamilyMassAt _ _ κ _ _ _ _
      (nativeCenteredZeroMeasure z γ (orders L hSide) (Ktor L) -
        nativeCenteredZeroMeasure z γ V Kplane) ≤ _
    exact (nativeJetFamilyMassAt_mono_spatial (base.2.degree 0)
      (fun l => ⟨.inl ⟨0, base.2.positive 0 l⟩⟩) (T L) hκ' ρ 1 1 (base.2.directions 0) _).trans h

end TiltedIsing.Impl.RG.Weak51.WardMerger
