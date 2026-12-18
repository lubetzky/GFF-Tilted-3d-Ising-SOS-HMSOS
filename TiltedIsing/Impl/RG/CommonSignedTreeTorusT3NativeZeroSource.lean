-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceBoundary
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceQuadratic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledStopAlignment
import Mathlib.Tactic

/-! # The native zero-source provider on the T3 terminal frame -/

public section

open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable local instance nativeZeroSourceExternalRing (n : ℕ) :
    IsTopologicalRing (TiltedIsing.Impl.Grassmann.Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (TiltedIsing.Impl.Grassmann.Algebra n) inferInstance

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Grassmann Lozenge Packet3 Transfer
open scoped FirstSourceGaussianBanach

noncomputable section

/-- Native stopped zero-source data on the matched member and its terminal
enumeration, including the signed full-product comparison (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def PhysicalT3NativeZeroSourceTorus
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (Δ : ℂ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L : ℝ) : Prop :=
  let O := P.O i z
  let A₀ := movingNativeChart O
  let chart := physicalNativeShellChart A₀
  let setup := sourceFastSetup (P.fast i) z
  let D := rgDressedFourierDispersion setup
  let δ := coefficientRgMovingScale Cd cd β
  let e := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
  let pPlus := rgFourierProjection (physicalDispersionPlusCenter setup)
  let pMinus := rgFourierProjection (physicalDispersionMinusCenter setup)
  RgFourCharacterReconstruction T i.val ∧
  LastModeCanonicalTwistDataAt F hβ hξ hT i.val D Δ ρ Cdet A S g ∧
  ∀ (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist),
    ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
      (selected : Fin 2 → Fin G.modes) (r : ℝ) (phase rem : ℂ),
      hf ▸ frame.member = z ∧ r ≠ 0 ∧
      let J := frame.J
      let q := physicalT3NativeMomentum G A₀
      let mode ν := rgFourierProjection (chart.shell.p ν + q (selected ν))
      let B := rgKasteleynModeBasis T.basis
      let θ := rgKasteleynModeShift T G.twist
      let det := deletedDeterminant B θ D (mode 0) (mode 1)
      let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
      let W₀ := physicalT3NativeStoppedPolynomial G A₀ u J selected
        (physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
          (∅ : Finset CoefficientRgEdge) 0)
      let aug := grassmannScalarPart 2 W₀
      let bare ν := (T.scale : ℂ) *
        (physicalT3TerminalDenominator G A₀ J (u J).1 (selected ν) /
          (1 + KernelChart.z (u J).1))
      let Pθ := phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
        (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * det * Complex.exp rem
      let Z₀ := rgBerezin F β hβ ξ hξ T hT i.val G.twist hy.1 (fun _ => 0)
      PhysicalT3TerminalGeometry G A₀ u selected J lo hi ∧
      Z ≠ 0 ∧ frame.scale = ((T.scale : ℂ) / Z) ^ (1 / 2 : ℂ) ∧ aug ≠ 0 ∧
      (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 = ((T.scale : ℂ) ^ 2)⁻¹ ∧
      phase = (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ ∧
      ‖rem‖ ≤ Cr * δ ∧ ‖rem‖ ≤ ρ ∧
      Z₀ = Pθ * berezin 2 (aug⁻¹ • W₀) ∧
      ∃ data : WitnessLastModeZeroSource T G.twist D Δ Z₀ ρ,
        data.plusZero = pPlus ∧ data.minusZero = pMinus ∧
        data.plusMode = mode 0 ∧ data.minusMode = mode 1 ∧ data.prefactor = Pθ ∧
        aug⁻¹ • W₀ = NormedSpace.exp data.action ∧
        (let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
         Cdet⁻¹ * scale ≤ ‖det‖ ∧ ‖det‖ ≤ Cdet * scale) ∧
        ‖Pθ‖ ≤ (Cdet * Real.exp ρ) * hmsosCanonicalSourceNormalization T D Δ ∧
        (∀ ν : Fin 2, ‖bare ν - (T.scale : ℂ) * D (mode ν)‖ ≤ Cq * e ∧
          ‖(T.scale : ℂ) * D (mode ν)‖ ≤ K) ∧
        (∃ up um v : ℂ,
          data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
            v • (pair 0 0 * pair 1 1) ∧
          ‖bare 0‖ ≤ A ∧ ‖bare 1‖ ≤ A ∧
          ‖up‖ + ‖um‖ + ‖v‖ ≤ S ∧ ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ ∧
          (Real.pi / (2 * F.shapeConstant * T.scale) ≤ dist (mode 0) pPlus →
            g ≤ ‖bare 0‖) ∧
          (Real.pi / (2 * F.shapeConstant * T.scale) ≤ dist (mode 1) pMinus →
            g ≤ ‖bare 1‖)) ∧
        ‖Z₀ - (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ *
            (Complex.exp ((rgTorusVolume T : ℂ) * Δ) * ∏ k ∈ rgMomentumGrid B θ, D k)‖ ≤
          L * (δ + e) * hmsosCanonicalSourceNormalization T D Δ

/-- The zero-source provider on the zero-source size threshold of the
same native partition contract. -/
@[expose] def PhysicalT3NativeZeroSourceAt
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (Δ : ℂ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
    (H lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (T : RGTorusShape) (hT : T ∈ F.tori), rgTorusShapeNorm T ≤ H →
    N₀ ≤ (T.scale : ℕ) →
    PhysicalT3NativeZeroSourceTorus hβ hξ P i z Δ u hT
      lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L

end

end TiltedIsing.Impl.RG.Weak51

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Transfer Grassmann
open scoped FirstSourceGaussianBanach

/-- The native geometry selects the witnesses' modes in the same order
and in the product metric, including ties. -/
theorem PhysicalT3TerminalGeometry.selectedNearest
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3TerminalGeometry G A u selected J lo hi) (w : Fin 2) :
    IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgFourierProjection (A.shell.p w))
      (rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))) :=
  h.2.2.2.1.isNearestRgMomentum w

/-- The two selected indices give distinct Fourier modes once the mesh
radii fit inside the separation of the two physical centers. -/
theorem PhysicalT3TerminalGeometry.selectedModes_ne_of_centerSeparation
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi H : ℝ}
    (h : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (hShape : rgTorusShapeNorm T ≤ H) :
    let p w := rgFourierProjection (A.shell.p w)
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < dist (p 0) (p 1) →
    mode 0 ≠ mode 1 := by
  intro p mode hSep hEq
  have hRadius (w : Fin 2) :
      dist (mode w) (p w) ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) := by
    obtain ⟨k, hk, hd⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hShape) (rgKasteleynModeShift T G.twist) (p w)
    exact ((h.selectedNearest w).2 k hk).trans hd
  have h0 : dist (p 0) (mode 0) ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) := by
    rw [dist_comm]
    exact hRadius 0
  have h1 := hRadius 1
  rw [← hEq] at h1
  linarith [dist_triangle (p 0) (mode 0) (p 1)]

/-- The native bare quadratic correction uses the denominator on the
very selected index of the stopped polynomial. The covering radius
supplies the required momentum bound without any further selection. -/
theorem physicalT3_selectedBareQuadratic_sub_dispersion_le_of_geometry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi H K : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (hlo : 0 < lo) (hshape : rgTorusShapeNorm T ≤ H) (hK : 0 ≤ K)
    (hz : ∀ k, ‖physicalShellRatio (u J).1 k‖ ≤ 1 / 4) (w : Fin 2) :
    let q := physicalT3NativeMomentum G A (selected w)
    ‖localDispersion A.shell w q - linearDispersion A.shell w q‖ ≤ K * ‖q‖^2 →
    ‖(T.scale : ℂ) * (physicalT3TerminalDenominator G A J (u J).1 (selected w) /
        (1 + KernelChart.z (u J).1)) -
      (T.scale : ℂ) * localDispersion A.shell w q‖ ≤
      K * ((2 * Real.pi) * H)^2 * (Real.sqrt (A.shell.dStar.val / lo) + 1) *
        (T.scale : ℝ) ^ (-1 / 2 : ℝ) := by
  intro q hTaylor
  let h := (u J).1
  let z := physicalShellRatio h
  have hNear := hGeo.2.2.2.1
  have hq : ‖q‖ ≤ ((2 * Real.pi) * H) / (T.scale : ℝ) := by
    simpa only [mul_div_assoc] using (hNear.coveringRadius hshape w).1
  have hN : (1 : ℝ) ≤ T.scale := by
    exact_mod_cast (Nat.succ_le_iff.mpr T.scale.pos)
  have hLast : z J = KernelChart.z h := physicalShellRatio_at_last h
  have hTerminal : physicalT3TerminalDenominator G A J h (selected w) =
      physicalItem4OldDenominator A J z w q := by
    unfold physicalT3TerminalDenominator physicalItem4OldDenominator
    rw [hNear.1 w, hLast]
    rfl
  have he := physicalT3_nativeBareQuadratic_sub_dispersion_le_of_plateau A J (by
    have := hGeo.1
    omega) z w q (T.scale : ℝ) lo ((2 * Real.pi) * H) K hN hlo hGeo.2.1
    hz (hGeo.2.2.2.2.1 w) hK hq hTaylor
  rwa [← hTerminal, hLast, Complex.ofReal_natCast] at he

/-- The chart identifies the local dispersion in the actual
native stop with the dressed Fourier dispersion at the corresponding
momentum. The half-scale change preserves both functions and centers. -/
theorem physicalT3_nativeLocalDispersion_eq_dressedFourier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (w : Fin 2) (q : ℝ × ℝ) :
    let A := movingNativeChart (P.O i z)
    localDispersion A.shell w q = rgDressedFourierDispersion (sourceFastSetup (P.fast i) z)
      (rgFourierProjection (A.shell.p w + q)) := by
  intro A
  rw [rgDressedFourierDispersion_projection]
  exact (P.chart i z).2.2.1 (A.shell.p w + q)

/-- At a good twist the lower bound for the matched spectral symbol
leaves half its margin for the native quadratic error. The distance
and lower bound may be taken with the common shape cap `H`. -/
theorem physicalT3_selectedBareQuadratic_lower_of_goodTwist
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi H K c : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (hlo : 0 < lo) (hShape : rgTorusShapeNorm T ≤ H) (hH : 0 < H) (hK : 0 ≤ K)
    (hc : 0 < c) (hz : ∀ k, ‖physicalShellRatio (u J).1 k‖ ≤ 1 / 4) (w : Fin 2) :
    let q := physicalT3NativeMomentum G A (selected w)
    let bare := (T.scale : ℂ) * (physicalT3TerminalDenominator G A J (u J).1 (selected w) /
        (1 + KernelChart.z (u J).1))
    let g := c * (Real.pi / (4 * H))
    ‖localDispersion A.shell w q - linearDispersion A.shell w q‖ ≤ K * ‖q‖^2 →
    c * ‖q‖ ≤ ‖localDispersion A.shell w q‖ →
    K * ((2 * Real.pi) * H)^2 * (Real.sqrt (A.shell.dStar.val / lo) + 1) *
      (T.scale : ℝ) ^ (-1 / 2 : ℝ) ≤ g →
    Real.pi / (2 * H * T.scale) ≤
      dist (rgFourierProjection (A.shell.p w + q)) (rgFourierProjection (A.shell.p w)) →
    0 < g ∧ g ≤ ‖bare‖ := by
  intro q bare g hTaylor hLower hSmall hGood
  let N := (T.scale : ℝ)
  let b := (T.scale : ℂ) * localDispersion A.shell w q
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.pos
  have hq : ‖q‖ =
      dist (rgFourierProjection (A.shell.p w + q)) (rgFourierProjection (A.shell.p w)) := by
    have hGrid := physicalT3_nativeGrid_projection_and_distance G A (selected w)
    dsimp only at hGrid
    rw [hGeo.2.2.2.1.1 w] at hGrid
    rw [← hGrid.1] at hGrid
    exact hGrid.2
  have hb : 2 * g ≤ ‖b‖ := by
    dsimp only [b]
    rw [norm_mul, Complex.norm_natCast]
    change 2 * g ≤ N * ‖localDispersion A.shell w q‖
    calc
      2 * g = N * (c * (Real.pi / (2 * H * N))) := by
        dsimp only [g]
        field_simp [hH.ne', hN.ne']
        <;> ring
      _ ≤ N * (c * ‖q‖) := by
        rw [hq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGood hc.le) hN.le
      _ ≤ N * ‖localDispersion A.shell w q‖ := mul_le_mul_of_nonneg_left hLower hN.le
  have hErr : ‖bare - b‖ ≤ g :=
    (physicalT3_selectedBareQuadratic_sub_dispersion_le_of_geometry G A u selected J lo hi H K
      hGeo hlo hShape hK hz w hTaylor).trans hSmall
  have hTriangle := norm_sub_le bare (bare - b)
  rw [sub_sub_cancel] at hTriangle
  exact ⟨by dsimp only [g]; positivity, by linarith⟩

/-- Turn the actual ordered native zero-source readouts into the last-mode witness. The nearest-mode fields come from the native geometry
and the prefactor retains the Fourier Jacobian phase. -/
theorem physicalT3_nativeLastModeWitness_of_terminalReadouts
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi ρ : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (D : FourierTorus → ℂ) (Δ Z₀ phase rem : ℂ) (UV : Algebra G.modes)
    (act : Algebra 2)
    (hAct : ∃ a b v : ℂ, act = a • pair 0 0 + b • pair 1 1 + v • (pair 0 0 * pair 1 1))
    (hZeros : ∀ k, D k = 0 ↔ k = rgFourierProjection (A.shell.p 0) ∨
      k = rgFourierProjection (A.shell.p 1)) :
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let W := physicalT3NativeStoppedPolynomial G A u J selected UV
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
    let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      D (mode 0) (mode 1)
    let P := phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt * Complex.exp rem
    mode 0 ≠ mode 1 → Z ≠ 0 →
    phase = (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ → ‖rem‖ ≤ ρ →
    (grassmannScalarPart 2 W)⁻¹ • W = NormedSpace.exp act →
    Z₀ = P * berezin 2 ((grassmannScalarPart 2 W)⁻¹ • W) →
    ∃ data : WitnessLastModeZeroSource T G.twist D Δ Z₀ ρ,
      data.plusZero = rgFourierProjection (A.shell.p 0) ∧
      data.minusZero = rgFourierProjection (A.shell.p 1) ∧
      data.plusMode = mode 0 ∧ data.minusMode = mode 1 ∧ data.prefactor = P ∧ data.action = act := by
  intro mode W Z Dt P hNe hZ hPhase hRem hExp hModel
  have hPref := (physicalT3_nativePrefactor_of_terminalScalar T G.twist
    (P := P) (Δ := Δ) (Dt := Dt) hZ hPhase hRem rfl).2
  refine ⟨{
    plusZero := rgFourierProjection (A.shell.p 0)
    minusZero := rgFourierProjection (A.shell.p 1)
    zeros := hZeros
    plusMode := mode 0
    minusMode := mode 1
    plusMode_nearest := hGeo.selectedNearest 0
    minusMode_nearest := hGeo.selectedNearest 1
    modes_ne := hNe
    prefactor := P
    action := act
    action_shape := hAct
    prefactor_formula := hPref
    partition_formula := hModel.trans (congrArg (fun x => P * berezin 2 x) hExp)
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The shared native last-mode witness pays the prefactor input in
the sourced terminal estimate. Both scales use the same bulk scalar. -/
theorem physicalT3_nativePrefactorBound_of_witness
    {T : RGTorusShape} {y : Fin 3 → ℂ} {D : FourierTorus → ℂ} {Δ Z₀ : ℂ} {ρ Cdet : ℝ}
    (w : WitnessLastModeZeroSource T y D Δ Z₀ ρ) (hCdet : 0 < Cdet) :
    let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      D w.plusMode w.minusMode
    let d := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
    Cdet⁻¹ * d ≤ ‖Dt‖ → ‖Dt‖ ≤ Cdet * d →
    PhysicalT3NativePrefactorBound T D Δ w.prefactor (Cdet * Real.exp ρ) := by
  intro Dt d hLow hHigh
  unfold PhysicalT3NativePrefactorBound
  rw [hmsosCanonicalSourceNormalization_eq_sampled T D (Δ' := Δ) rfl]
  exact (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
    hLow hHigh w.prefactor_formula).2

end TiltedIsing.Impl.RG.Packet3
