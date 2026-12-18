-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalPinProfiles
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionTaggedPin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMarkov
import Mathlib.Tactic

/-! # Selected receiver inputs for the exceptional omission profile -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    (∅ : Finset CoefficientRgEdge)

/-- The denominator margin and selected degree-scale reserve convert the weighted pinned-leg cap
into the numerical pin budget used by the all-input tagged estimate. The degree ratio is at least
one, so the same fixed constant covers every emitted degree. -/
theorem s8ExceptionalPinBudget_of_selectedScaleAndDenominatorReserves
    {A t KExc Bw Gline v δ : ℝ} (hδ : 0 ≤ δ) (hA : 0 < A) (ht : 0 < t)
    (hKExc : 0 ≤ KExc) (hAt : t ≤ A)
    (hBudget : 2 * Bw ≤ A * KExc * (A / t)^2)
    (hDen : ENNReal.ofReal (1 / 2 : ℝ) ≤
      1 - 4 * (ENNReal.ofReal Gline * ENNReal.ofReal δ / ENNReal.ofReal v)) :
    ∀ n, (ENNReal.ofReal δ /
      (1 - 4 * (ENNReal.ofReal Gline * ENNReal.ofReal δ / ENNReal.ofReal v))) *
        ENNReal.ofReal Bw ≤
      ENNReal.ofReal (A * (KExc * δ * (A / t)^(n+2))) := by
  have hratio : 1 ≤ A / t := (le_div_iff₀ ht).2 (by simpa using hAt)
  intro n
  have hdiv : ENNReal.ofReal δ /
      (1 - 4 * (ENNReal.ofReal Gline * ENNReal.ofReal δ / ENNReal.ofReal v)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal δ := by
    apply ENNReal.div_le_of_le_mul
    calc
      ENNReal.ofReal δ =
          (ENNReal.ofReal 2 * ENNReal.ofReal δ) * ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ)]
            congr 1
            ring
      _ ≤ (ENNReal.ofReal 2 * ENNReal.ofReal δ) *
          (1 - 4 * (ENNReal.ofReal Gline * ENNReal.ofReal δ / ENNReal.ofReal v)) :=
        mul_le_mul_right hDen _
  have hpow : (A / t)^2 ≤ (A / t)^(n+2) :=
    pow_le_pow_right₀ hratio (by omega)
  have hcoeff : 2 * Bw ≤ A * KExc * (A / t)^(n+2) :=
    hBudget.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hreal : 2 * δ * Bw ≤ A * (KExc * δ * (A / t)^(n+2)) := by
    calc
      2 * δ * Bw = δ * (2 * Bw) := by ring
      _ ≤ δ * (A * KExc * (A / t)^(n+2)) :=
        mul_le_mul_of_nonneg_left hcoeff hδ
      _ = A * (KExc * δ * (A / t)^(n+2)) := by ring
  calc
    _ ≤ (ENNReal.ofReal 2 * ENNReal.ofReal δ) * ENNReal.ofReal Bw :=
      mul_le_mul' hdiv le_rfl
    _ = ENNReal.ofReal (2 * δ * Bw) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ)]
    _ ≤ ENNReal.ofReal (A * (KExc * δ * (A / t)^(n+2))) :=
      ENNReal.ofReal_le_ofReal hreal

/-- The selected pin inputs on one receiver datum. `carrierCap` is the weighted pinned-leg
carrier estimate; the remaining fields are the selected tagged-row and activity controls needed
to turn it into the exceptional history profile. -/
structure S8ExceptionalDatumPinInputs
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β)
    (η A t scale δ KExc Bw Gline v M A₀ a : ℝ) : Prop where
  rowPin : S8ExceptionalRowPinCap d A
  weights : (P.cut d.i).cutoff.weights = (P.K d.i).weights
  radius : d.receivingRadius ≠ 0
  separation : 6 * (P.cut d.i).cutoff.d.val <
    ‖liquidRootPlus (P.cut d.i).cutoff.weights - liquidRootMinus (P.cut d.i).cutoff.weights‖
  slow : ∀ i, physicalTorusUVIntegratedDiagonal d.G
      (P.O d.i d.y) 0 i ≠ 0 →
    0 < torusFirstStepActualModeCutoff (P.cut d.i).cutoff d.G.twist
      (d.G.grid i).2⁻¹
  chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
    Nonempty (TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
  twistZero : d.G.twist 0 = 1
  twistOne : ‖d.G.twist 1‖ = 1
  twistTwo : ‖d.G.twist 2‖ = 1
  etaPos : 0 < η
  scalePos : 0 < A
  scaleAtLeastT : t ≤ A
  tPos : 0 < t
  kExcNonneg : 0 ≤ KExc
  scaleReserve : 2 * Bw ≤ A * KExc * (A / t)^2
  denominatorReserve : ENNReal.ofReal (1 / 2 : ℝ) ≤
    1 - 4 * (ENNReal.ofReal Gline * ENNReal.ofReal δ /
      ENNReal.ofReal v)
  stencilMass : (Fintype.card X[d.T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
        ‖uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1 χ‖) ≤ M
  stencilError : (Fintype.card X[d.T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
        ‖kasteleynSymbol (P.K d.i).weights
          (torusFirstStepActualModeMomentum d.G.twist χ) *
            uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1 χ - 1‖) ≤ A₀
  determinant : ∀ (chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p)), ∀ p tag,
    vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0
  line : ∀ x, (∑' y,
      ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine d.T 0
          (uvTaggedSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
            d.receivingRadius d.G.sites 1) x y)) ≤ ENNReal.ofReal Gline
  activity : ∀ (chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p)), ∀ x,
    (∑' p : TorusFirstTreesInput d.T J[d.T],
      if x ∈ torusFirstTreesInputSupport p then
        (if p.isLeft then
          ENNReal.ofReal (Real.exp ((A * (4 * Real.exp 4)) *
            (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
            (ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize p)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity d.Q d.hT
                (P.K d.i).weights d.G.twist η M chart p))
        else 0) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (torusFirstTreesInputSupport p)
      else 0) ≤ ENNReal.ofReal δ
  carrierCap : (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
      ENNReal.ofReal (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
        (P.cut d.i) d.receivingRadius x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt
          ((scale / 2) * (uvSectionOwnerDist d.T 0 x.1 + 1))))) ≤ ENNReal.ofReal Bw

/-- The carrier cap and selected tagged pin inputs give the exceptional size profile on one
receiver tuple, with the exact moving-scale and degree budget expected. -/
theorem uvSectionS8JointMemberExceptionalProfile_of_selectedCarrierAndPins
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {β : ℝ}
    (S : S8Selection F W) (d : UVSectionS8PhysicalDatum (F.D.slice β) S.P β)
    {η A t KExc Bw Gline v M A₀ a : ℝ}
    (hδ : 0 ≤ coefficientRgMovingScale S.Cd S.cd β)
    (hPins : S8ExceptionalDatumPinInputs d η A t S.s.val
      (coefficientRgMovingScale S.Cd S.cd β) KExc Bw Gline v M A₀ a)
    (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η / 4)
    (hM : 0 ≤ M) (hv : 0 < v) (ha : 0 ≤ a) :
    ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
        uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
          d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2) ≤
      ENNReal.ofReal (KExc * coefficientRgMovingScale S.Cd S.cd β *
        (A / t)^(n+2)) := by
  classical
  let δ : ℝ := coefficientRgMovingScale S.Cd S.cd β
  let B : ℕ → ℝ := fun n => KExc * δ * (A / t)^(n+2)
  let chart : ∀ p : TorusFirstTreesInput d.T J[d.T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p) :=
    fun p tag => Classical.choice (hPins.chart p tag)
  have hδ' : 0 ≤ δ := hδ
  have hBudget := s8ExceptionalPinBudget_of_selectedScaleAndDenominatorReserves hδ' hPins.scalePos
    hPins.tPos hPins.kExcNonneg hPins.scaleAtLeastT hPins.scaleReserve
    hPins.denominatorReserve
  have hTuple : S8ExceptionalTuplePinCap d η A B := by
    intro n slot
    have hTuple' := uvSectionNativeHistory_allInputTuplePin_physical_of_taggedBudget
      (hβ := d.hβ) (hξ := d.hξ) (Q := d.Q) (hT := d.hT) (G := d.G)
      (cut := S.P.cut d.i) (S := d.frame) (O := S.P.O d.i d.y)
      (ix := d.nativeIx) (w := (S.P.K d.i).weights)
      (hw := hPins.weights) (r := d.receivingRadius) hPins.radius hPins.separation
      (scale := A) hPins.slow chart hPins.twistZero hPins.twistOne hPins.twistTwo
      hPins.etaPos hA₀ hA₀η hM hPins.scalePos hv
      (Gline := ENNReal.ofReal Gline) (δ := ENNReal.ofReal δ) (B := B)
      (Bw := Bw) (a := a) (s' := S.s.val) ha hPins.stencilMass hPins.stencilError
      (hPins.determinant chart) hPins.line (hPins.activity chart) hPins.carrierCap hBudget
    simpa only [B, δ] using hTuple' n slot
  have hProfile := uvSectionS8JointMemberOmissionSizeProfile_of_allInputPin
    (d := d) (η := η) (A := A) (B := B) hPins.scalePos hPins.rowPin hTuple
  simpa only [B, δ] using hProfile

/-- The exceptional profile consumed follows eventually from selected receiver pin
controls, including the weighted carrier cap and the selected tagged-row inputs. -/
theorem selectedOmissionExceptionalProfile_of_selectedCarrierAndPins
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ)
    {η A t KExc Bw Gline v M A₀ a : ℝ}
    (hDelta : ∀ᶠ β : ℝ in atTop,
      0 ≤ coefficientRgMovingScale S.Cd S.cd β)
    (hPins : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      S8ExceptionalDatumPinInputs (s8DatumOfTuple S x).toPhysicalDatum η A t
        S.s.val (coefficientRgMovingScale S.Cd S.cd β)
        KExc Bw Gline v M A₀ a)
    (hA₀ : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      0 ≤ A₀ ∧ Real.sqrt A₀ ≤ η / 4)
    (hM : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β, 0 ≤ M)
    (hv : 0 < v) (ha : 0 ≤ a) :
    ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let δ := coefficientRgMovingScale S.Cd S.cd β
      ∀ n (i : Fin (n+2)),
        (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
          (∏ l : Fin (j.1+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
            d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
            d.receivingRadius i j.2) ≤
        ENNReal.ofReal (KExc * δ * (A / t)^(n+2)) := by
  filter_upwards [hPins, hA₀, hM, hDelta] with β hPinsβ hA₀β hMβ hδ
  intro x
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  have hProfile := uvSectionS8JointMemberExceptionalProfile_of_selectedCarrierAndPins
    S d hδ (hPinsβ x) (hA₀β x).1 (hA₀β x).2 (hMβ x) hv ha
  simpa only using hProfile

/-- The profile and reserve are now supplied in the receiver-tuple form. -/
theorem selectedOmissionExceptionalProfileAndReserve_of_selectedCarrierAndPins
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ)
    {η A t rate KExc Bw Gline v M A₀ a : ℝ}
    (hEta : 0 < η) (hRate : 0 ≤ rate)
    (hSeed : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ))
    (hDelta : ∀ᶠ β : ℝ in atTop,
      0 ≤ coefficientRgMovingScale S.Cd S.cd β)
    (hPins : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      S8ExceptionalDatumPinInputs (s8DatumOfTuple S x).toPhysicalDatum η A t
        S.s.val (coefficientRgMovingScale S.Cd S.cd β)
        KExc Bw Gline v M A₀ a)
    (hA₀ : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      0 ≤ A₀ ∧ Real.sqrt A₀ ≤ η / 4)
    (hM : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β, 0 ≤ M)
    (hv : 0 < v) (ha : 0 ≤ a) :
    (∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let δ := coefficientRgMovingScale S.Cd S.cd β
      ∀ n (i : Fin (n+2)),
        (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
          (∏ l : Fin (j.1+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
            d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
            d.receivingRadius i j.2) ≤
        ENNReal.ofReal (KExc * δ * (A / t)^(n+2))) ∧
    (∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let sc := S.s.val / 2
      let N := (d.T.scale : ℝ)
      Real.exp (-((η/2) * ((F.D.slice β).cstar * N))) ≤
        Real.exp (-rate * Real.sqrt (N * sc))) := by
    exact ⟨selectedOmissionExceptionalProfile_of_selectedCarrierAndPins
      S Nseed hDelta hPins hA₀ hM hv ha,
    selectedOmissionExceptionalReserve_of_scaleFloor S Nseed hEta hRate hSeed⟩

/-- Choosing the receiver floor by the squared-rate ceiling supplies the numerical seed side
condition for the exceptional reserve. -/
theorem selectedOmissionExceptionalReserve_of_ceilFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) {η rate : ℝ}
    (hEta : 0 < η) (hRate : 0 ≤ rate) :
    let Nseed := ⌈(4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2)⌉₊
    ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let sc := S.s.val / 2
      let N := (d.T.scale : ℝ)
      Real.exp (-((η/2) * ((F.D.slice β).cstar * N))) ≤
        Real.exp (-rate * Real.sqrt (N * sc)) := by
  dsimp only
  apply selectedOmissionExceptionalReserve_of_scaleFloor S _ hEta hRate
  exact Nat.le_ceil _

end TiltedIsing.Impl.RG.Packet3
