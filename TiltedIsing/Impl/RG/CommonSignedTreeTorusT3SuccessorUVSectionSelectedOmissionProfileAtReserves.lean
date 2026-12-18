-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionLengthWeightedProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionOmissionDegreeBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiving
import Mathlib.Tactic

/-! # Selected omission profiles at the S-8 reserves -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- The two omission profiles at one selected receiver, using the reserves fixed by S-8. -/
@[expose] def S8SelectedOmissionProfileAtDatum
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (β : ℝ)
    (d : UVSectionS8PhysicalDatum (F.D.slice β) S.P β)
    (η rate CL CE : ℝ) : Prop :=
  let a := 2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2)
  let sc := S.s.val / 2
  let N := (d.T.scale : ℝ)
  let δ := coefficientRgMovingScale S.Cd S.cd β
  let cap (exc : Bool) :=
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      (∀ n (i : Fin (n+2)), (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        let m := uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ
          d.hT d.G d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2
        if exc then (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) * m
        else m * ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
          (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).getD 0))))
        ≤ ENNReal.ofReal (B n)) ∧
      (∑' n : ℕ, ENNReal.ofReal (S.ρ ^ (n+2) * sc ^ (((n+2 : ℕ) : ℝ)/2-2) *
        (if exc then Real.exp (-(η/2) * ((F.D.slice β).cstar * N))
         else Real.exp (-((a/2) * Real.sqrt (sc * (vacuumTreeSystole d.T/4))))) *
        (((n+2 : ℕ) : ℝ) * B n))) ≤
        ENNReal.ofReal ((if exc then CE else CL) * δ *
          Real.exp (-rate * Real.sqrt (N*sc)))
  cap false ∧ cap true

/-- The receiver profiles are only required above the temperature-dependent site floor. -/
@[expose] def S8SelectedOmissionProfileAtFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (Nsite : ℝ → ℕ)
    (η rate CL CE : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop,
    ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
      ∀ x : S8ReceiverTuple S Nseed β,
        S8SelectedOmissionProfileAtDatum S β (s8DatumOfTuple S x).toPhysicalDatum
          η rate CL CE

/-- The carrier profile, the all-input size reserve, and the physical chart-scale row
transport give both selected omission profiles when their reserves share one strict degree ratio.
The carrier and size caps are named estimates; the proof transports defined lengths, charges
`none` lengths by size, and sums the degree fibers. -/
def S8SelectedOmissionProfileInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (β : ℝ) (η rate Kroot Ksize Abar tRoot : ℝ)
    (d : UVSectionS8PhysicalDatum (F.D.slice β) S.P β) : Prop :=
  ∃ (R κ' s' Cint Cgram κ s c₁ cΓ κ₀ κ₁ : ℝ),
    VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y) R ∧
    Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing (S.P.O d.i d.y)
        (movingNativeCorrectionSymbol (S.P.O d.i d.y))) κ' s' Cint Cgram) ∧
    Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing (S.P.O d.i d.y)
        (vacuumPlanarSectionDiagonal (S.P.O d.i d.y) 0)) κ s c₁ cΓ) ∧
    s ≤ 1 ∧
    (∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ κ₀) ∧
    (∀ w, ‖lastMode_compensatingJetCoefficient
        (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient
        (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ κ₁) ∧
    2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1 ∧
    d.receivingRadius ≠ 0 ∧
    uvExternalL1 d.T (S.P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar ∧
    (∀ slot : (∀ j : Σ k : ℕ,
        UVSmallTupleCarrier (F.D.slice β) d.T k, Fin j.2.2.val.degree),
      uvSectionNativeOmissionCarrierProfile β d.ξ d.hT d.G d.nativeIx
        (S.P.cut d.i) d.receivingRadius tRoot
        (2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) (S.s.val / 2)
        0 d.frame (S.P.O d.i d.y) slot
        (ENNReal.ofReal (Kroot * coefficientRgMovingScale S.Cd S.cd β))) ∧
    (∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
        uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
          (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2) ≤
      ENNReal.ofReal (Ksize * coefficientRgMovingScale S.Cd S.cd β *
        (Abar / tRoot)^(n+2))) ∧
    Real.exp (-((S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
        Real.sqrt ((S.s.val / 2) * (vacuumTreeSystole d.T / 4)))) ≤
      Real.exp (-rate * Real.sqrt ((d.T.scale : ℝ) * (S.s.val / 2))) ∧
    Real.exp (-(η/2) * ((F.D.slice β).cstar * (d.T.scale : ℝ))) ≤
      Real.exp (-rate * Real.sqrt ((d.T.scale : ℝ) * (S.s.val / 2)))

/-- A receiver-level profile constructor with explicit target decay comparisons. -/
theorem s8SelectedOmissionProfileAtDatum_of_caps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (β : ℝ)
    (d : UVSectionS8PhysicalDatum (F.D.slice β) S.P β)
    (η rate Kroot Ksize Abar tRoot : ℝ)
    (hη : 0 ≤ η) (hKroot : 0 ≤ Kroot) (hKsize : 0 ≤ Ksize)
    (hAbar : 0 < Abar) (htRoot : 0 < tRoot)
    (hRatio : (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1)
    (budget : ℝ)
    (hBudget :
      ( (Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
        (Ksize * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ budget)
    (hInputs : S8SelectedOmissionProfileInputs S β η rate Kroot Ksize Abar tRoot d) :
    S8SelectedOmissionProfileAtDatum S β d η rate
      ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2))
      (budget - ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2))) := by
  classical
  rcases hInputs with ⟨R, κ', s', Cint, Cgram, κ, s, c₁, cΓ, κ₀, κ₁,
    hR, hCbox, hHbox, hs1, hk0, hk1, hqInput, hRadius, hA, hCarrierProfile,
    hSizeProfile, hLongReserve, hExceptionalReserve⟩
  rcases hCbox with ⟨hC⟩
  rcases hHbox with ⟨hH⟩
  let sc : ℝ := S.s.val / 2
  let a : ℝ := 2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2)
  let δ : ℝ := coefficientRgMovingScale S.Cd S.cd β
  let ratio : ℝ := Abar / tRoot
  let q : ℝ := (S.ρ * Real.sqrt sc) * ratio
  let geom : ℝ := q^2 * (2-q) / (1-q)^2
  let KLong : ℝ := Abar⁻¹ * Kroot + Ksize
  let CL : ℝ := KLong * sc⁻¹^2 * geom
  let CE₀ : ℝ := Ksize * sc⁻¹^2 * geom
  let BLong : ℕ → ℝ := fun n => KLong * δ * ratio^(n+2)
  let BExc : ℕ → ℝ := fun n => Ksize * δ * ratio^(n+2)
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hsc : 0 < sc := by dsimp [sc]; exact div_pos S.s.property (by norm_num)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg (mul_nonneg (by norm_num) S.κ.property.le) (Real.sqrt_nonneg _)
  have hδ : 0 ≤ δ := by
    change 0 ≤ S.Cd.val * Real.exp (-S.cd.val * Real.rpow β (2 / 5 : ℝ))
    exact mul_nonneg S.Cd.property.le (Real.exp_nonneg _)
  have hratio : 0 ≤ ratio := div_nonneg hAbar.le htRoot.le
  have hq : q = (S.ρ * Real.sqrt sc) * (Abar / tRoot) := by rfl
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by simpa [q, sc] using hRatio
  have hgeom : 0 ≤ geom := by
    dsimp [geom]
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg q) (by linarith)
    · exact sq_nonneg (1-q)
  have hAbarInv : 0 ≤ Abar⁻¹ := inv_nonneg.mpr hAbar.le
  have hKLong : 0 ≤ KLong := by dsimp [KLong]; positivity
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hCE₀ : 0 ≤ CE₀ := by dsimp [CE₀]; positivity
  have hBudget' : CL + CE₀ ≤ budget := by
    simpa only [CL, CE₀, KLong, sc, q, geom] using hBudget
  have hCLbudget : CL ≤ budget := by linarith
  have hCEbudget : CE₀ ≤ budget - CL := by linarith
  have hLongProfile (n : ℕ) (i : Fin (n+2)) :
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
          (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2 *
          ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
            (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).getD 0)))) ≤
        ENNReal.ofReal (BLong n) := by
    let Bsize : ℕ → ℝ := fun m => Ksize * δ * ratio^(m+2)
    have hAll := uvSectionNativeOmission_allLengthProfile_le_of_carrierAndSizeProfiles
      (F := F) (β := β) d hR hC hH hs1
      hk0 hk1 hqInput (ρ := S.ρ) (sc := sc) (Abar := Abar)
      (t := S.ρ * Real.sqrt sc * Abar) (tRoot := tRoot) (a := a) (η := η)
      hρ hsc hAbar rfl htRoot hRadius hA ha hη
      (ENNReal.ofReal (Kroot * δ)) hCarrierProfile Bsize
      (by intro m; dsimp [Bsize]; positivity) hSizeProfile
    have hfactor : 0 ≤ Abar⁻¹ * (Abar / tRoot)^(n+2) := by positivity
    have hBsize : 0 ≤ Bsize n := by dsimp [Bsize]; positivity
    have hFirst :
        ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2)) *
          ENNReal.ofReal (Kroot * δ) =
        ENNReal.ofReal
          (Abar⁻¹ * (Abar / tRoot)^(n+2) * (Kroot * δ)) := by
      rw [ENNReal.ofReal_mul hfactor]
    have hAdd :
        ENNReal.ofReal
          (Abar⁻¹ * (Abar / tRoot)^(n+2) * (Kroot * δ)) +
          ENNReal.ofReal (Bsize n) = ENNReal.ofReal (BLong n) := by
      rw [← ENNReal.ofReal_add (by positivity) hBsize]
      congr 1
      dsimp [BLong, Bsize, KLong, δ, ratio]
      ring
    calc
      _ ≤ ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2)) *
          ENNReal.ofReal (Kroot * δ) + ENNReal.ofReal (Bsize n) := by
        simpa only [Bsize] using hAll n i
      _ = ENNReal.ofReal (BLong n) := by rw [hFirst, hAdd]
  have hExcProfile (n : ℕ) (i : Fin (n+2)) :
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
            (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2) ≤
        ENNReal.ofReal (BExc n) := by
    simpa only [BExc, δ, ratio] using hSizeProfile n i
  have hLongB : ∀ n, 0 ≤ BLong n := by
    intro n
    dsimp [BLong]
    positivity
  have hExcB : ∀ n, 0 ≤ BExc n := by
    intro n
    dsimp [BExc]
    positivity
  let target : ℝ := rate * Real.sqrt ((d.T.scale : ℝ) * sc)
  have hLongDecay' : Real.exp (-((a/2) *
      Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) ≤ Real.exp (-target) := by
    convert hLongReserve using 1 <;> congr 1 <;> dsimp [a, sc, target] <;> ring
  have hExcDecay' : Real.exp (-((η/2) *
      ((F.D.slice β).cstar * (d.T.scale : ℝ))) ) ≤ Real.exp (-target) := by
    simpa [target, sc] using hExceptionalReserve
  have hLongSeries := uvSectionNativeOmission_degreeBudget_of_geometricMajorant
    hρ hsc hAbar.le htRoot hKLong hδ hLongDecay' hq hq0 hq1 BLong hLongB
    (by intro n; rfl)
  have hExcSeries := uvSectionNativeOmission_degreeBudget_of_geometricMajorant
    hρ hsc hAbar.le htRoot hKsize hδ hExcDecay' hq hq0 hq1 BExc hExcB
    (by intro n; rfl)
  have hExcCoeff : CE₀ * δ * Real.exp (-target) ≤
      (budget - CL) * δ * Real.exp (-target) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCEbudget hδ) (Real.exp_pos _).le
  unfold S8SelectedOmissionProfileAtDatum
  simp only [Bool.false_eq_true, ite_false, ite_true]
  refine ⟨⟨BLong, hLongB, hLongProfile, ?_⟩, ⟨BExc, hExcB, hExcProfile, ?_⟩⟩
  · have hLongSeries' :
        (∑' n : ℕ, ENNReal.ofReal
          (S.ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) *
            Real.exp (-((a/2) * Real.sqrt (sc * (vacuumTreeSystole d.T/4)))) *
            (((n+2 : ℕ) : ℝ) * BLong n))) ≤
          ENNReal.ofReal
            (((Abar⁻¹ * Kroot + Ksize) * sc⁻¹^2 * geom) * δ *
              Real.exp (-rate * Real.sqrt ((d.T.scale : ℝ) * sc))) := by
      simpa only [target, ← neg_mul] using hLongSeries
    exact hLongSeries'
  · have hSeries' :
        (∑' n : ℕ, ENNReal.ofReal
          (S.ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) *
            Real.exp (-(η/2) * ((F.D.slice β).cstar * (d.T.scale:ℝ))) *
            (((n+2 : ℕ) : ℝ) * BExc n))) ≤
          ENNReal.ofReal (CE₀ * δ * Real.exp (-target)) := by
        simpa only [target, ← neg_mul] using hExcSeries
    have hExcCoeff' : CE₀ * δ * Real.exp (-target) ≤
        (budget - ((Abar⁻¹ * Kroot + Ksize) * sc⁻¹^2 * geom)) *
          δ * Real.exp (-target) := by
      simpa only [CL] using hExcCoeff
    have hExcSeriesOut := hSeries'.trans (ENNReal.ofReal_le_ofReal hExcCoeff')
    simpa only [CE₀, δ, target, sc, geom, q, ratio, ← neg_mul] using hExcSeriesOut

/-- The selected profiles hold uniformly over the receiver domain beginning at the chosen
temperature-dependent floor. The length-transfer parameter is tied to the physical row scale;
the larger carrier parameter makes the degree ratio strictly less than one. -/
theorem s8SelectedOmissionProfileAtFloor_of_uniformInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (Nsite : ℝ → ℕ)
    (η rate Kroot Ksize Abar tRoot budget : ℝ)
    (hη : 0 ≤ η) (hKroot : 0 ≤ Kroot) (hKsize : 0 ≤ Ksize)
    (hAbar : 0 < Abar) (htRoot : 0 < tRoot)
    (hRatio : (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1)
    (hBudget :
      ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
      (Ksize * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ budget)
    (hInputs : ∀ᶠ β : ℝ in atTop,
      ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8SelectedOmissionProfileInputs S β η rate Kroot Ksize Abar tRoot
            (s8DatumOfTuple S x).toPhysicalDatum) :
    ∃ CL CE : ℝ, 0 ≤ CL ∧ 0 ≤ CE ∧ CL + CE = budget ∧
      S8SelectedOmissionProfileAtFloor S N Nsite η rate CL CE := by
  let sc : ℝ := S.s.val / 2
  let q : ℝ := (S.ρ * Real.sqrt sc) * (Abar / tRoot)
  let geom : ℝ := q^2 * (2-q) / (1-q)^2
  let KLong : ℝ := Abar⁻¹ * Kroot + Ksize
  let CL : ℝ := KLong * sc⁻¹^2 * geom
  let CE₀ : ℝ := Ksize * sc⁻¹^2 * geom
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hsc : 0 < sc := by dsimp [sc]; exact div_pos S.s.property (by norm_num)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by simpa [q, sc] using hRatio
  have hgeom : 0 ≤ geom := by
    dsimp [geom]
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg q) (by linarith)
    · exact sq_nonneg (1-q)
  have hKLong : 0 ≤ KLong := by dsimp [KLong]; positivity
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hCE₀ : 0 ≤ CE₀ := by dsimp [CE₀]; positivity
  have hBudget' : CL + CE₀ ≤ budget := by
    simpa only [CL, CE₀, KLong, sc, q, geom] using hBudget
  have hCLle : CL ≤ budget := by linarith
  have hCEle : CE₀ ≤ budget - CL := by linarith
  refine ⟨CL, budget - CL, hCL, by linarith, by ring, ?_⟩
  unfold S8SelectedOmissionProfileAtFloor
  filter_upwards [hInputs] with β hInputsβ
  intro Nseed hNseed x
  exact s8SelectedOmissionProfileAtDatum_of_caps S β
    (s8DatumOfTuple S x).toPhysicalDatum η rate Kroot Ksize Abar tRoot hη hKroot hKsize
    hAbar htRoot hRatio budget hBudget (hInputsβ Nseed hNseed x)

end TiltedIsing.Impl.RG.Packet3
