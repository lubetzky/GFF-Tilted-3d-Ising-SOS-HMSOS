-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectedMarkovInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberNativeOmissionExceptionalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberNativeOmissionLongMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionAllInputSizeProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionTaggedPin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedImageTransport
import Mathlib.Tactic

/-! # Selected all-order profiles for the native omission component -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    (∅ : Finset CoefficientRgEdge)

local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

/-- The selected long and exceptional history profiles on one receiving tuple. The decay
constants are fixed outside temperature and window quantifiers; the two branches may use
different nonnegative degree budgets. -/
@[expose] def selectedOmissionProfiles {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) (a η rate CL CE : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
    let d := (s8DatumOfTuple S x).toPhysicalDatum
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
          ENNReal.ofReal ((if exc then CE else CL) * δ * Real.exp (-rate * Real.sqrt (N*sc)))
    cap false ∧ cap true

/-- The selected Markov contracts give the spectral, stencil, determinant, site, fast-line,
and weighted pinned-leg caps on the same joint datum. The site floor is explicit in
`hSite` and `hSeed`; unresolved fast-line and weighted-rate exports remain named inputs. -/
theorem uvSectionS8JointMemberOmissionSelectedMarkovCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (ηsite Msite siteRate Bsite : ℝ) (Nsite : ℕ) (lo : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hηsite : 0 < ηsite)
    (hSite : UVSectionLongNativeSiteBudget d ηsite Msite siteRate Bsite)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hChart : UVSectionLongNativeChartCaps d)
    (hStencil : UVSectionLongNativeStencilCaps d Nsite lo ηsite hH hlo hηsite)
    {κline Ci Cg Mline a : ℝ} (ha : 0 ≤ a) (hFloor : a ≤ floorRate)
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline)
    (hFastData : UVSectionLongNativeFastLineData d κline Ci Cg Mline)
    (hExternal : UVSectionLongNativeExternalRate d)
    (hWeightedRate : UVSectionLongNativeWeightedLegRateCap d a) :
    ∃ (chart : ∀ p : TorusFirstTreesInput d.T
        (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
          (∅ : Finset CoefficientRgEdge)),
        Bool → TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
      (Mspec A₀ Lfast : ℝ) (Bw : ℝ≥0∞),
      let V := (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)
      let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
      let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
      V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ Mspec ∧
      V⁻¹ * (∑ χ : χs,
        ‖kasteleynSymbol (P.K d.i).weights
          (torusFirstStepActualModeMomentum d.G.twist χ) * symbol χ - 1‖) ≤ A₀ ∧
      (∀ p tag, vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
        ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0) ∧
      (∀ x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        (∑' p : TorusFirstTreesInput d.T
          (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
            (∅ : Finset CoefficientRgEdge)),
          if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
            ENNReal.ofReal (Real.exp (siteRate * vacuumTorusInputSize p)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity d.Q d.hT (P.K d.i).weights
                d.G.twist ηsite Msite chart p)
          else 0) ≤ ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)) ∧
      (let f (q : HexCoord ⧸ Γ[d.T]) :=
        (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℂ)⁻¹ *
          ∑ χ : χs, symbol χ * χ (-q)
       firstStepTorusWeightedNorm Γ[d.T] (a * Real.sqrt (s.val / 2)) f ≤ Lfast) ∧
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          (d.receiverRadius d.hReceiverPoint) a (s.val / 2) 1
          (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤ Bw := by
  exact uvSectionLongNativeSelectedMarkovInputs_of_contracts d ηsite Msite siteRate Bsite
    Nsite lo hH hlo hηsite hSite hSeed hChart hStencil ha hFloor hFastRate hFastData
    hExternal hWeightedRate

/-- At tag `1`, the tagged covariance is exactly the physical effective covariance used by
the row estimate. This is the identity needed to use the all-input BBF pin on the same datum. -/
theorem uvSectionS8JointMemberOmissionTagOneCovariance
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) :
    uvTaggedSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i) d.receivingRadius
      d.G.sites 1 =
    physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
      d.receivingRadius d.G.sites 0 :=
  (uvTaggedImageData_one d.G d.frame (P.O d.i d.y) (P.cut d.i) d.receivingRadius d.G.sites).1

/-- The explicit `hPinBudget` converts the shared selected Markov caps into the tagged all-input
tuple pin. Specializing the tag to `1` and transporting its covariance identity gives the physical
covariance required by the absolute size-profile conversion. The cutoff separation, slow-mode
positivity, rooted activity, and numerical pin budget remain named inputs where has not
discharged them. -/
theorem uvSectionNativeHistory_allInputTuplePin_physical_of_taggedBudget
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (chart : ∀ p : TorusFirstTreesInput T J[T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M scale v : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M) (hscale : 0 < scale) (hv : 0 < v)
    (Gline δ : ℝ≥0∞) (B : ℕ → ℝ) (Bw a s' : ℝ) (ha : 0 ≤ a)
    (hSpec : (Fintype.card X[T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[T]) ℂ, ‖uvTaggedNativeFastSample G S O 1 χ‖) ≤ M)
    (hStencil : (Fintype.card X[T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[T]) ℂ,
        ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
          uvTaggedNativeFastSample G S O 1 χ - 1‖) ≤ A₀)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0)
    (hLine : ∀ x, (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
      (2 * vacuumTorusSelectedSupportLine T 0
        (uvTaggedSiteCovariance G S O cut r G.sites 1) x y)) ≤ Gline)
    (hActivity : ∀ x, (∑' p : TorusFirstTreesInput T J[T],
      if x ∈ torusFirstTreesInputSupport p then
        (if p.isLeft then
          ENNReal.ofReal (Real.exp ((scale * (4 * Real.exp 4)) *
            (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
            (ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize p)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))
        else 0) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
            (torusFirstTreesInputSupport p)
      else 0) ≤ δ)
    (hBw : (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤ ENNReal.ofReal Bw)
    (hPinBudget : ∀ n, (δ / (1 - 4 * (Gline * δ / ENNReal.ofReal v))) *
      ENNReal.ofReal Bw ≤ ENNReal.ofReal (scale * B n)) :
    ∀ n (slot : ∀ (k : ℕ), ∀ (Q₀ : Fin (k+1) → TorusFirstTreesInput T J[T]),
      ∀ (h : {h : UVNativeTupleHistory Q₀ // 0 < h.degree}), Fin h.val.degree),
      (∑' k : ℕ, ∑' Q₀ : Fin (k+1) → TorusFirstTreesInput T J[T],
        ∑' h : {h : UVNativeTupleHistory Q₀ // 0 < h.degree},
          ((∏ l : Fin (k+1), ENNReal.ofReal
              (Real.exp (η * vacuumTorusInputSize (Q₀ l)))) *
            ENNReal.ofReal (scale^h.val.degree)) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
                (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
                (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
            ENNReal.ofReal
              (uvPinnedLegNorm G S O ix cut r
                (h.val.emitter (slot k Q₀ h)).2)) ≤ ENNReal.ofReal (scale * B n) := by
  have h := uvSectionNativeHistory_allInputTuplePin_of_taggedEstimate
    hβ hξ Q hT G cut S O ix w hw r hr hsep 1 hslow chart hy₀ hy₁ hy₂
    hη hA₀ hA₀η hM hscale hv Gline δ B Bw a s' ha hSpec hStencil hdet hLine
    hActivity hBw hPinBudget
  rw [(uvTaggedImageData_one G S O cut r G.sites).1] at h
  exact h

/-- The all-input size-profile conversion, applied to this joint member. `hRow` is the
physical pinned receiving-column estimate; `hTuplePin` is the tagged BBF all-input estimate after
the tag-one covariance identity above. -/
theorem uvSectionS8JointMemberOmissionSizeProfile_of_allInputPin
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (η A : ℝ) (B : ℕ → ℝ) (hA : 0 < A)
    (hRow : ∀ {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory d.T k)
      (e : n+2 = physicalT3OuterEmittedDegree h.val),
      uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h ≤
        ENNReal.ofReal
          (‖physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist
              (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y)
                (P.cut d.i) d.receivingRadius d.G.sites 0)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              ((uvFieldHistoryTupleEquiv d.T k h).2.assign (n := 1) (fun _ => 0)) Fin.elim0‖ *
            (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
              d.receivingRadius
              ((uvFieldHistoryTupleEquiv d.T k h).2.emitter
                (Fin.cast ((uvFieldHistoryTupleEquiv_degree h).trans e.symm).symm i)).2 *
              A^(n+1))))
    (hTuplePin : ∀ n
      (slot : ∀ (k : ℕ) (Q : Fin (k+1) → TorusFirstTreesInput d.T
          (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
            (∅ : Finset CoefficientRgEdge))),
        (h : {h : UVNativeTupleHistory Q // 0 < h.degree}) → Fin h.val.degree),
      (∑' k : ℕ, ∑' Q : Fin (k+1) → TorusFirstTreesInput d.T
          (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
            (∅ : Finset CoefficientRgEdge)),
        ∑' h : {h : UVNativeTupleHistory Q // 0 < h.degree},
          ((∏ l : Fin (k+1), ENNReal.ofReal
              (Real.exp (η * vacuumTorusInputSize (Q l)))) *
            ENNReal.ofReal (A^h.val.degree)) *
            ‖physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist
                (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y)
                  (P.cut d.i) d.receivingRadius d.G.sites 0)
                (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
                (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
            ENNReal.ofReal
              (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
                d.receivingRadius (h.val.emitter (slot k Q h)).2)) ≤
        ENNReal.ofReal (A * B n)) :
    ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
            (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2) ≤
        ENNReal.ofReal (B n) := by
  exact uvSectionNativeHistoryAbsoluteSizeProfile_le_of_rowEstimate_and_allInputTuplePin
    F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
    η A B hA hRow hTuplePin

/-- The exact connected-degree factor left after putting the BBF degree weight into the rooted
profile and choosing `q < 1`. This is the scalar series in the fourth step of the omission. -/
theorem uvSectionNativeOmission_degreeGeometricFactor {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, ((n+2 : ℕ) : ℝ) * q^(n+2)) = q^2 * (2-q) / (1-q)^2 := by
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq]
    exact hq1
  have hGeom := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hGeom0 := hasSum_geometric_of_lt_one hq hq1
  have hShift : HasSum (fun n : ℕ => ((n+2 : ℕ) : ℝ) * q^n)
      (q / (1-q)^2 + 2 * (1-q)⁻¹) := by
    convert hGeom.add (hGeom0.mul_left 2) using 1 <;> simp [add_mul]
  calc
    _ = q^2 * (∑' n : ℕ, ((n+2 : ℕ) : ℝ) * q^n) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [pow_add]
      ring
    _ = q^2 * (q / (1-q)^2 + 2 * (1-q)⁻¹) := by rw [hShift.tsum_eq]
    _ = q^2 * (2-q) / (1-q)^2 := by field_simp; ring

end TiltedIsing.Impl.RG.Packet3
