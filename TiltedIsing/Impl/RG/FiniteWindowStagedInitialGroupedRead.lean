-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialSignedRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGrouped
import TiltedIsing.Impl.RG.SelectedFiniteWindowVertexRead
import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation

/-! # Stage-zero signed testing after grouping coupling orders -/

public section

open MeasureTheory Metric
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped ENNReal NNReal SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun Packet7R1

/-- Testing after the signed sum over coupling orders gives the actual
stage-zero mixed derivative, with each chirality tested in its own profile. -/
theorem packet9StageZero_preparedCoord_eq_groupedWords_of_setwise
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (hStop : 0 < jointStop w)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (N : ℕ) (hCut : (w.M : ℤ) = (N : ℤ)+k+1)
    (hTop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top N n)
    (hTopN : 1 ≤ N) (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty)
    (V : (Fin S.card → Bool × Bool) → (Fin m → ℤˣ) → VM S.card m)
    (hV : ∀ β ω, IsFiniteMeasure (V β ω).variation) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs := packet7C3PositionScale_pos w.D
    let hT := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    let K := packet7C3WardTransferSet w.L w.M
    let Z (i : Fin m) (χ : ℤˣ) := packet7C3WardSpatialProfile T K
      (packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i (decide (χ = 1)))))
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let row (β : Fin S.card → Bool × Bool) (ω : Fin m → ℤˣ) (r : ℕ) :=
      finiteWindowMarkedUVRow w g top N (Finset.card_pos.mpr hS)
        (fun i χ => if χ = ω i then 1 else 0) β r ω
    (∀ β ω, (∑' r, (row β ω r).variation Set.univ) < ⊤) →
    (∀ β ω E, MeasurableSet E → HasSum (fun r => row β ω r E) (V β ω E)) →
    (∑ ω : Fin m → ℤˣ, ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c w.L T d S β
      (fun i => Z i (ω i)) y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (V β ω)]) =
      gmt20MixedDerivative (fun t => packet9PreparedShellCoordinates w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) 0 t S) := by
  classical
  intro P c s T hs hT K Z d row hMass hSetwise
  letI : Fact (0 < T) := ⟨hT⟩
  let F (β : Fin S.card → Bool × Bool) (ω : Fin m → ℤˣ) :=
    packet7C3WardRetainedTest c w.L T d S β (fun i => Z i (ω i))
  let read (β : Fin S.card → Bool × Bool) (ω : Fin m → ℤˣ) (U : VM S.card m) :=
    ∫ᵛ y, F β ω y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]
  have hF (β : Fin S.card → Bool × Bool) (ω : Fin m → ℤˣ) :=
    packet7C3WardRetainedTest_measurable_bounded c w.L T d S β (fun i => Z i (ω i))
      (fun i => packet7C3WardSpatialProfile_continuous _ _ _)
  have hPair (β : Fin S.card → Bool × Bool) (ω : Fin m → ℤˣ) :
      HasSum (fun r => read β ω (row β ω r)) (read β ω (V β ω)) := by
    letI : IsFiniteMeasure (V β ω).variation := hV β ω
    letI (r : ℕ) : IsFiniteMeasure (row β ω r).variation :=
      ⟨((ENNReal.le_tsum r).trans_lt (hMass β ω))⟩
    obtain ⟨hMeas, B, hBound⟩ := hF β ω
    exact receivingWord_hasSum_restoredIntegral_of_setwise T (row β ω) (V β ω)
      (hMass β ω).ne (hSetwise β ω) _ hMeas hBound
  have hGrouped := hasSum_sum (s := Finset.univ) fun ω _ =>
    hasSum_sum (s := Finset.univ) fun β _ => hPair β ω
  have hRaw := packet9StageZero_preparedMarkedCoord_hasSum w g hm J hStop hR hg hN
    hVac k hk top N hCut hTop hTopN hSide hS
  let U (β : Fin S.card → Bool × Bool) (ω : Fin m → ℤˣ) (r : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 N r (fun i => decide (ω i = 1)) β
      (.inl ⟨0, Finset.card_pos.mpr hS⟩)
  let z := zAt w g 0
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv : Continuous (nativeUVTorusPotential T s hT hs) := (H T hT hSide).continuous
  have hTerm (r : ℕ) :
      (∑ ω, ∑ β, read β ω (row β ω r)) =
      (1+z)⁻¹ ^ (S.card/2) * ∑ ω : Fin m → ℤˣ,
        (((g : ℂ) / (P.discriminant : ℂ))^r *
          ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
          (m.factorial : ℂ) * ∑ β, read β ω (U β ω r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    haveI : Nonempty (Fin (r + m)) := ⟨⟨0, by omega⟩⟩
    letI : IsFiniteMeasure (U β ω r).variation :=
      topCoefficient_finiteVariation T hT s hs hv top 0 N _ _ _
    let W := referenceUV_restoreCoefficient T (U β ω r)
    letI : IsFiniteMeasure W.variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U β ω r))
    obtain ⟨hMeas, B, hBound⟩ := hF β ω
    have hScale (a : ℂ) : read β ω (a • U β ω r) = a * read β ω (U β ω r) := by
      unfold read
      rw [referenceUV_restoreCoefficient_smul]
      exact vectorIntegral_smul_complexMeasure W a _ hMeas
        (Integrable.of_bound hMeas.aestronglyMeasurable B (Filter.Eventually.of_forall hBound))
    unfold row finiteWindowMarkedUVRow
    dsimp only
    change read β ω (_ • U β ω r) = _
    rw [hScale]
    simp only [ite_true, Finset.prod_const_one, mul_one, P, s, c, z]
    ring
  exact hGrouped.unique (hRaw.congr_fun hTerm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
