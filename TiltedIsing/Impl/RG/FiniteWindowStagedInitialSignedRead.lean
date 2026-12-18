-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialTransfers
public import TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVRestored
public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput

/-! # Signed readback of the cutoff Schwartz tests at stage zero -/

public section

open MeasureTheory Metric
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann
open TwoRun Packet7R1

private theorem nativeReceivingLowModeProjection_stageZero (c L : ℝ) :
    nativeReceivingLowModeProjection c L 0 = AlgHom.id ℂ (Alg (irDim c L)) := by
  classical
  have hMode (i : Fin (irDim c L)) : i ∈ lowShellModes c L 0 := by
    have hi := ((irEquiv c L).symm i).1.property
    have hi' : planeNorm (adaptedMode L ((irEquiv c L).symm i).1.val) < c :=
      (Finset.mem_filter.mp hi).2
    simpa only [lowShellModes, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, div_one]
      using hi'.le
  simp only [nativeReceivingLowModeProjection_eq, hMode, if_true]
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  change torus (fun _ => 1) (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ v
  rw [torus, ExteriorAlgebra.map_apply_ι]
  congr 1
  ext i
  exact one_mul (v i)

/-- The actual stage-zero coordinate, at distinct source slots, is the
signed series of restored UV coefficients tested by the Fourier polynomial
of the native cutoff. The finite transfer mask preserves the source polynomial
and the test retains its source chirality and field calibrations. -/
theorem packet9StageZero_preparedMarkedCoord_hasSum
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
    {S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))} (hS : S.Nonempty) :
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
    let o : Fin S.card ⊕ Fin m := .inl ⟨0, Finset.card_pos.mpr hS⟩
    let z := zAt w g 0
    HasSum (fun r : ℕ => (1+z)⁻¹ ^ (S.card/2) * ∑ ω : Fin m → ℤˣ,
      (((g : ℂ) / (P.discriminant : ℂ))^r *
        ∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
        (m.factorial : ℂ) * ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c w.L T d S β
          (fun i => Z i (ω i)) y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_restoreCoefficient T (nativeUVC3TopCoefficient T s hT hs top 0 N r
              (fun i => decide (ω i = 1)) β o)])
      (gmt20MixedDerivative (fun t => packet9PreparedShellCoordinates w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) 0 t S)) := by
  classical
  intro P c s T hs hT K Z d o z
  letI : Fact (0 < T) := ⟨hT⟩
  let Φ := P.chart ∘ packet7C3WardPeriodicMode w.L
  let M (p : ℝ × ℝ) := if p ∈ K.image Φ then (1 : ℂ) else 0
  let b (i : Fin m) (χ : ℤˣ) := packet7C3WardPeriodizedFourier w.D w.L (fun p =>
    M p * packet9BareProfileFourier J (fun _ => 1) i χ p)
  obtain ⟨hGrid, hAction⟩ := packet9StageZero_wardTransferMask w g J
  have hGrid' (q : ℤ × ℤ) : M (Φ q) = if q ∈ K then 1 else 0 := hGrid q
  have hb (i : Fin m) (χ : ℤˣ) (q : ℤ × ℤ) : b i χ q =
      if q ∈ K then packet7C3WardPeriodizedFourier w.D w.L
        (packet8ProfileFourier (J i (decide (χ = 1)))) q else 0 := by
    have h := hGrid' q
    change M (P.chart (packet7C3WardPeriodicMode w.L q)) = _ at h
    simp only [b, packet7C3WardPeriodizedFourier, h, packet9BareProfileFourier, packet8ProfileFourier,
      inv_one, one_mul, P]
    split_ifs <;> simp
  have hMask (Y : Alg (irDim c w.L)) :
      (basis _).coord S (nativeReceivingLowModeProjection c w.L 0 Y) = (basis _).coord S Y := by
    rw [nativeReceivingLowModeProjection_stageZero, AlgHom.id_apply]
  have hRead := finiteWindowTransferUV_preparedMarkedCoord_hasSum_restored
    w g hm J (fun _ _ => M) hR hg hN hVac k hk top N hCut hTop hTopN hSide hS hMask
    (fun _ _ => K) (fun i χ q hq => by change b i χ q = 0; rw [hb, if_neg hq])
  have hProfile (i : Fin m) (χ : ℤˣ) : packet7C3WardSpatialProfile T K (b i χ) = Z i χ := by
    funext x
    unfold packet7C3WardSpatialProfile Z
    exact Finset.sum_congr rfl fun q hq => by rw [hb, if_pos hq]
  have hValue : (fun t => (basis _).coord S (nativeReceivingLowModeProjection c w.L 0
      (gmt20NativeShellInput P c w.L z
        (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * M
          (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0))))) =
      (fun t => packet9PreparedShellCoordinates w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) 0 t S) := by
    funext t
    have h := hAction t
    change packet9PilotAmplitudeHistory w g J (fun i e => t i * M
      (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0 = _ at h
    rw [hMask, h]
    simp only [packet9PreparedShellCoordinates, hStop, if_pos, P, c, z]
  dsimp only at hRead
  change HasSum _ (gmt20MixedDerivative (fun t => (basis _).coord S
    (nativeReceivingLowModeProjection c w.L 0 (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * M
        (P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val)) 0)))))) at hRead
  rw [hValue] at hRead
  simpa only [← hProfile] using hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
