-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslation
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSectorTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeMultiplier
import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import all TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumRoots
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import Mathlib.Tactic

/-! # Ordinary endpoints of the original native ultraviolet vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Grassmann Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "n[" T "]" => Fintype.card Q[T]

/-- The full zero-source UV logarithmic order is computed using the
original compatible site histories, with the native absorbed covariance
at cutoff zero. This is an equality at a single connected order before
any comparison to the plane or expansion into signed images. -/
theorem physicalT3_nativeUVVacuumOrder_eq_originalRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 (k+1) =
      ∑ i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) (k+1) 0,
        physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ i := by
  intro C
  have hX : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge)
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) = 0 := by
    ext e
    simp [torusFirstStepProjectSources]
  unfold physicalTorusUVSiteLogOrder
  simp only [Finset.image_empty, hX]
  exact physicalVacuumSiteOrder_eq_historySum F β ξ hT cut G.twist 0 k C

/-- For a translation-invariant signed vacuum weight, anchoring at a
cell of the input footprint costs exactly one quotient volume. The
footprint counts distinct cells on the quotient, including when some
input patches wrap. -/
theorem physicalT3_nativeUV_rootedSum_eq_volume
    {T : RGTorusShape} {ι : Type*} [Fintype ι]
    (translate : Q[T] → ι ≃ ι) (patch : ι → Finset Q[T])
    (hPatch : ∀ i, (patch i).Nonempty)
    (hShift : ∀ x i, patch (translate x i) = (patch i).map (Equiv.addRight x).toEmbedding)
    (a : ι → ℂ) (hInv : ∀ x i, a (translate x i) = a i) :
    (∑ i, a i) = (rgTorusVolume T : ℂ) *
      ∑ i, if 0 ∈ patch i then a i / ((patch i).card : ℂ) else 0 := by
  let Q := Q[T]
  let f (x : Q) (i : ι) := if x ∈ patch i then a i / ((patch i).card : ℂ) else 0
  have hPin (x : Q) (i : ι) : f x (translate x i) = f 0 i := by
    have hmem : x ∈ patch (translate x i) ↔ (0 : Q) ∈ patch i := by
      rw [hShift, Finset.mem_map]
      constructor
      · rintro ⟨y, hy, hxy⟩
        change y + x = x at hxy
        have hy₀ : y = 0 := add_right_cancel (hxy.trans (zero_add x).symm)
        simpa only [hy₀] using hy
      · intro hi
        exact ⟨0, hi, zero_add x⟩
    have hcard : (patch (translate x i)).card = (patch i).card := by
      rw [hShift, Finset.card_map]
    simp only [f, hmem, hInv, hcard]
  have hSum (x : Q) : (∑ i, f x i) = ∑ i, f 0 i := by
    rw [← (translate x).sum_comp (f x)]
    exact Finset.sum_congr rfl fun i _ => hPin x i
  have hOne (i : ι) : (∑ x, f x i) = a i := by
    have hn : ((patch i).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hPatch i))
    have hFilter : (Finset.univ : Finset Q).filter (fun x => x ∈ patch i) = patch i := by
      ext x
      simp
    dsimp only [f]
    rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  calc
    _ = ∑ i, ∑ x, f x i := Finset.sum_congr rfl fun i _ => (hOne i).symm
    _ = ∑ x, ∑ i, f x i := Finset.sum_comm
    _ = _ := by
      simp only [hSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [witnessLastMode_card_siteQuotient T]

/-- In the actual ultraviolet covariance, translating both site indices
keeps their reciprocal-grid difference and all native multipliers. -/
theorem physicalT3_nativeUVEffectiveSiteCovariance_translate_of_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hChart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2) (x : Q[T]) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let p := physicalT3NativeSiteTranslate T x
    C.submatrix p p = C := by
  intro C p
  ext b white
  let H := physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O w d hd hangle
    hChart hscale hO hinside cut hcut hsep r hr j
  change C (p b) (p white) = C b white
  dsimp only [C]
  rw [H (p b) (p white), H b white]
  have hAdd (q : Q[T]) : Equiv.addRight x q = q + x := rfl
  simp only [p, physicalT3NativeSiteTranslate, Equiv.trans_apply, Equiv.apply_symm_apply,
    hAdd, add_sub_add_right_eq_sub]

/-- On the shared member the native site covariance is
translation invariant on the very frame used in the ultraviolet order. -/
theorem physicalT3_nativeUVEffectiveSiteCovariance_translate_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) (r : ℝ) (hr : r ≠ 0) (j : Fin 2) (x : Q[T]) :
    let C := physicalTorusUVEffectiveSiteCovariance G frame (P.O i y) (P.cut i) r G.sites j
    let p := physicalT3NativeSiteTranslate T x
    C.submatrix p p = C := by
  cases frame with
  | mk family member discarded order J q scale hscale =>
    change family = P.fast i at hf
    subst family
    change member = y at hy
    subst member
    refine physicalT3_nativeUVEffectiveSiteCovariance_translate_of_chart G _
      (P.O i y) i.val P.d P.d_pos (P.angle i) rfl ?_ (P.chart i y)
      (P.inside i) (P.cut i) (P.cut_eq i) (P.sep i) r hr j x
    change firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith i.val (P.Wt i)) *
      s.val ≤ P.d
    rw [P.support_eq i, ← P.d_eq]

/-- Root the actual order on the union of the ordinary endpoint supports.
This is the footprint in `witnessFirstStepVacuumRootWeight_project`.
All endpoints keep their original slots, and the connected factorial
belongs to the whole tuple. -/
theorem physicalT3_nativeUVVacuumOrder_eq_rooted_of_covarianceTranslation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let Y (P : RGTorusPattern T) :=
      physicalTorusOuterSiteInput F β ξ hT cut G.twist
        (J := ∅) 0 (.inl P)
    let L := referenceUV_externalSubstitution (0 : GeneratorSpace n[T] →ₗ[ℂ] GeneratorSpace 0)
    let a (p : Fin (k+1) → RGTorusPattern T) :=
      (((k+1).factorial : ℂ)⁻¹) *
        grassmannScalarPart 0 (gaussianCovarianceJointCumulant C (fun v => L (Y (p v))))
    let patch (p : Fin (k+1) → RGTorusPattern T) :=
      witnessFirstStepVacuumCells (T := T) ⟨k, fun v => .inl (p v)⟩
    (∀ d : Q[T], C.submatrix (physicalT3NativeSiteTranslate T d) (physicalT3NativeSiteTranslate T d) = C) →
    physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 (k+1) =
      (rgTorusVolume T : ℂ) * ∑ p, if 0 ∈ patch p then a p / ((patch p).card : ℂ) else 0 := by
  intro C Y L a patch hC
  let e (d : Q[T]) : (Fin (k+1) → RGTorusPattern T) ≃ (Fin (k+1) → RGTorusPattern T) :=
    Equiv.piCongrRight fun _ => rgTorusTranslatePattern T d
  have hProject : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge)
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) = 0 := by
    ext e
    simp [torusFirstStepProjectSources]
  have hIns : physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist ∅ 0 = ∑ P, Y P := by
    change (∑ p : TorusFirstTreesInput T ∅, physicalTorusOuterSiteInput F β ξ hT cut G.twist 0 p) =
      ∑ P, Y P
    simp [TorusFirstTreesInput, Fintype.sum_sum_type, Y]
  have hY (d : Q[T]) (P : RGTorusPattern T) :
      Y (rgTorusTranslatePattern T d P) =
        ExteriorAlgebra.map (gaussianGeneratorMap (physicalT3NativeSiteTranslate T d)
          (physicalT3NativeSiteTranslate T d)) (Y P) := by
    let coef (R : RGTorusPattern T) := torusFirstTreesPatchInputSign R *
      rgTorusLabelledCoefficient F β ξ hT cut.cutoff.weights G.twist R
    have hYP (R : RGTorusPattern T) :
        Y R = coef R • (R.val.toList.map nativeSitePair).prod := by
      simp [Y, coef, physicalTorusOuterSiteInput, torusFirstTreesInputPattern,
        torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor,
        rgTorusPatternSourceMultiplier, nativeSiteWord_eq_pairProduct]
    rw [hYP, hYP, map_smul, nativeSitePairProduct_map_translate]
    have hCoeff : coef (rgTorusTranslatePattern T d P) = coef P := by
      have hInv := F.torus_translation_invariant β hβ ξ hξ T hT P (rgTorusTranslatePattern T d P)
        (rgTorusTranslatePattern_related d P)
      have hSlots : (rgTorusTranslatePattern T d P).val =
          P.val.map (rgTorusTranslateOrbit T d).toEmbedding := rfl
      unfold coef torusFirstTreesPatchInputSign rgTorusPatternSize rgTorusLabelledCoefficient
      rw [← hInv, hSlots, Finset.card_map, Finset.prod_map]
      rfl
    rw [hCoeff]
  have hInv (d : Q[T]) (p : Fin (k+1) → RGTorusPattern T) : a (e d p) = a p := by
    let τ := physicalT3NativeSiteTranslate T d
    let M := gaussianGeneratorMap τ τ
    let M' := gaussianExternalGeneratorMap (d := 0) τ τ
    have hComm (X : Algebra n[T]) : L (ExteriorAlgebra.map M X) = ExteriorAlgebra.map M' (L X) := by
      have hL : L = ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n[T]) (GeneratorSpace 0)) := by
        simp [L, referenceUV_externalSubstitution]
      rw [hL, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        ExteriorAlgebra.map_comp_map]
      rfl
    have hArgs (v : Fin (k+1)) : L (Y ((e d p) v)) = ExteriorAlgebra.map M' (L (Y (p v))) := by
      change L (Y (rgTorusTranslatePattern T d (p v))) = _
      rw [hY, hComm]
    dsimp only [a]
    simp_rw [hArgs]
    unfold M'
    rw [gaussianCovarianceJointCumulant_naturality, hC d]
  have hNonempty (p : Fin (k+1) → RGTorusPattern T) : (patch p).Nonempty :=
    vacuumCells_nonempty ⟨k, fun v => .inl (p v)⟩
  have hPatch (d : Q[T]) (p : Fin (k+1) → RGTorusPattern T) :
      patch (e d p) = (patch p).map (Equiv.addRight d).toEmbedding := by
    let B (q : Fin (k+1) → RGTorusPattern T) :=
      Finset.univ.biUnion fun v => rgTorusPatternSupport (q v)
    let E := (rgTorusTranslateGraph (rgPeriodLattice T.basis) d).toEquiv
    have hB : B (e d p) = (B p).map E.toEmbedding := by
      unfold B
      rw [Finset.map_eq_image, Finset.biUnion_image]
      apply Finset.biUnion_congr rfl
      intro v _
      change rgTorusPatternSupport (rgTorusTranslatePattern T d (p v)) = _
      exact (rgTorusTranslatePattern_support d (p v)).trans (Finset.map_eq_image _ _)
    change (B (e d p)).image Prod.fst = ((B p).image Prod.fst).map (Equiv.addRight d).toEmbedding
    rw [hB, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    rfl
  unfold physicalTorusUVSiteLogOrder
  simp only [Finset.image_empty, hProject, hIns]
  rw [UVVacuumSiteOrder_eq_tuple]
  exact physicalT3_nativeUV_rootedSum_eq_volume e patch hNonempty hPatch a hInv

/-- Every positive native UV vacuum order on the supplied member is
the original volume times its signed rooted order. The chart, cutoff,
counterterm and shifted covariance are those of that member. -/
theorem physicalT3_nativeUVVacuumOrder_eq_rooted_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    let O := P.O i y
    let cut := P.cut i
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let Y (R : RGTorusPattern T) :=
      physicalTorusOuterSiteInput F β ξ hT cut G.twist (J := ∅) 0 (.inl R)
    let L := referenceUV_externalSubstitution (0 : GeneratorSpace n[T] →ₗ[ℂ] GeneratorSpace 0)
    let a (p : Fin (k+1) → RGTorusPattern T) :=
      (((k+1).factorial : ℂ)⁻¹) *
        grassmannScalarPart 0 (gaussianCovarianceJointCumulant C (fun v => L (Y (p v))))
    let patch (p : Fin (k+1) → RGTorusPattern T) :=
      witnessFirstStepVacuumCells (T := T) ⟨k, fun v => .inl (p v)⟩
    physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 (k+1) =
      (rgTorusVolume T : ℂ) * ∑ p, if 0 ∈ patch p then a p / ((patch p).card : ℂ) else 0 :=
  physicalT3_nativeUVVacuumOrder_eq_rooted_of_covarianceTranslation F β hβ ξ hξ hT
    G frame (P.O i y) (P.cut i) r k
    (physicalT3_nativeUVEffectiveSiteCovariance_translate_on_member P i y G frame hf hy r hr 0)

end

end TiltedIsing.Impl.RG.Packet3
