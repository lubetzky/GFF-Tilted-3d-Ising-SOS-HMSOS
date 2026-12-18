-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletDiameterWeightedCoordinate
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedAllOutput
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedSupport
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # Weighted comparison on the canonical projected patches -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical

/-- Summability of the principal signed coordinates and the weighted all-output error bound. -/
abbrev LastModeMovingCanonicalSignedMassBound
    (F : DressedDispersionSourceFastFamily) (a₀ C₀ Cg : ℝ) : Prop :=
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex)),
      (∀ i, (rgPlanarPatternSize (p i).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * (a + cD) ≤ C₁.rowExponent →
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    ∀ {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (_ : Function.Injective rows)
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (Z : Fin (m + 1) → rgPeriodLattice T.basis)
        (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          ((patch (columns j).1).black l + (Z (columns j).1).val)
          ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) γ
    let c j := contractionResidualWhite h (finCongr hk j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    ∀ {e d : ℕ} (l : Fin (e + 1) → FirstTreePatchLabel n)
      (occ : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + (e + 1)))
      (_ : ∀ i, (rows i).1 = occ.blackVertex i) (_ : ∀ j, (columns j).1 = occ.whiteVertex j)
      (_ : ContractionHistoryCompatible S.toList occ.blackVertex occ.whiteVertex h)
      (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
      (_ : Function.Injective out),
    ∀ (rB rW : ℝ), 0 ≤ rB → 0 ≤ rW →
      Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
        ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) →
      let Γ := rgPeriodLattice T.basis
      let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (k + 1)) :=
        if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      let rowMass (i : Fin S.toList.length) :=
        ∑' γ : torusFirstStepModePeriodLattice T,
          let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
            torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
          firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
      let legMass (i : Fin (e + 1)) := Real.exp (2 * cD) *
        (if (l i).2 then
          firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
        else firstNodeBlackExternalCost (patch (l i).1.1) cut.cutoff.weights cut.profile.toFun
          cut.cutoff.d.1 (2 * cD) rB (l i).1.2)
      let b v j := (patch v).black j
      let w v j := (patch v).white j
      let cB := rB / Real.sqrt cut.cutoff.d.1
      let cW := rW * Real.sqrt cut.cutoff.d.1
      let planarDet X := ∫ s in cube, (wickResidualMatrix S occ.blackVertex occ.whiteVertex X s h).det
      let Q := HexCoord ⧸ Γ
      let support := {U : Finset (Fin (2 * d)) // U.card = e + 1}
      let enum (U : support) : Fin (e + 1) ≃ U.val :=
        (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
      let v (U : support) (i : Fin (e + 1)) := (enum U i).val
      ∀ (pin : Fin (e + 1)),
      let Γm := torusFirstStepModePeriodLattice T
      let coord (p : Q) := -torusFirstStepModeQuotientEquiv T p
      let W (U : Finset (Fin (2 * d))) :=
        Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γm (coord ∘ Prod.fst ∘ out) U))
      let I (j : Fin (e + 1)) := (Fin (m + 1) → Γ) × {δ : Fin (e + 1) → Γ // δ j = 0}
      let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
      let exterior := torusFirstTreesTransformExternal K
        (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
      let actual (U : Finset (Fin (2 * d))) :=
        ∑ label, torusFirstStepBBFCoordinateSummand occ C (exterior ∘ l) U S h label
      let principal (U : support) (p : I pin) :=
        ∑ σ : Equiv.Perm (Fin (e + 1)),
          ((occ.wickSign * (contractionHistorySign h : ℂ)) *
            (monomialBasis d).coord U.val (ExteriorAlgebra.ιMulti ℂ (e + 1)
              (fun i => Pi.single (v U (σ i)) 1))) *
            (contractionCovarianceProduct (entry p.1 0) h *
              ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w (l i) (out (v U (σ i))).2
                (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * planarDet (entry p.1 0)
      let reference (U : Finset (Fin (2 * d))) :=
        if hU : U.card = e + 1 then ∑' p, principal ⟨U, hU⟩ p else 0
      (∀ U, Summable (principal U)) ∧
      (∑ U, W U * ‖actual U - reference U‖) ≤
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
            ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
          (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i

/-- The signed moving BBF error on all physical supports of a positive-degree
canonical history, with the numerical all-output residual bound from the matched
fast kernel (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    LastModeMovingCanonicalSignedMassBound F a₀ C₀ (3 * (Cfast + 1)) := by
  have hbound :=
    lastMode_movingRegularForest_weightedAllOutputResidualMass_le_of_matchedKernel_and_fastBounds F hfast
  intro a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent n patch q k rows columns hrows S hS h hk row col ST K C entry
    c cube c₀ η hc₀ hη e d l occ hr hc hcompat out hout rB rW hrB hrW hf Γ R B rowMass legMass b w cB cW
    planarDet Q support enum vOut pin Γm coord W I x exterior actual principal reference
  let weight (p : Q × (Fin e → Q)) := Real.exp (cD * Real.sqrt (finiteVolumeJetDiameter Γm
    (coord ∘ Fin.cons (α := fun _ => Q) p.1 p.2)))
  let P i := torusFirstTrees_projectPlanarPattern T (p i).1 (hi i)
  have hcut i := lastMode_movingVacuum_canonicalPatch_eq_cutOpen_of_small A hT L M
    (p i) (hi i) (hsmall i)
  choose u v hB hW hpatch using hcut
  let V i := (rgPlanarPatternSupportFinset (p i).1).image Prod.fst
  have hchart i := torusFirstStep_planarPattern_neighbourChart_injOn A hT (p i).1 (hsmall i)
  have hb i j : blackVertex ((patch i).black j) ∈ rgPlanarPatternSupportFinset (p i).1 := by
    have hmem : firstTreePatchVertexEquiv (blackVertex ((patch i).black j)) ∈
        firstTreePatchSupport (patch i) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [show patch i = (firstTreeCanonicalInputData L M (p i)).2.2 from rfl,
      firstTreeCanonicalInputData_support] at hmem
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hmem
    exact (firstTreePatchVertexEquiv.injective he) ▸ hw
  have hw i j : whiteVertex ((patch i).white j) ∈ rgPlanarPatternSupportFinset (p i).1 := by
    have hmem : firstTreePatchVertexEquiv (whiteVertex ((patch i).white j)) ∈
        firstTreePatchSupport (patch i) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [show patch i = (firstTreeCanonicalInputData L M (p i)).2.2 from rfl,
      firstTreeCanonicalInputData_support] at hmem
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hmem
    exact (firstTreePatchVertexEquiv.injective he) ▸ hw
  have hmem i j : (patch i).black j ∈ V i ∧ (patch i).white j ∈ V i :=
    ⟨Finset.mem_image.mpr ⟨_, hb i j, rfl⟩, Finset.mem_image.mpr ⟨_, hw i j, rfl⟩⟩
  have hends i : s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
    simpa only [row, col, hr, hc] using
      contractionHistoryCompatible_get S.toList occ.blackVertex occ.whiteVertex h hcompat i
  have hn i : n i = rgPlanarPatternSize (p i).1 := firstTreeCanonicalInputData_size L M (p i)
  have hq : q ≤ ∑ i, rgPlanarPatternSize (p i).1 := by
    simpa only [Fintype.card_fin, Fintype.card_sigma, hn] using Fintype.card_le_of_injective rows hrows
  have hcount : (k + 1 : ℝ) ≤ ∑ i, (rgPlanarPatternSize (p i).1 : ℝ) := by
    have hNat : k + 1 ≤ ∑ i, rgPlanarPatternSize (p i).1 :=
      (hk.le.trans (Nat.sub_le _ _)).trans hq
    exact_mod_cast hNat
  have hp := hbound a cD ha haa hcD A hT P (fun i => (p i).1) u v patch hB hW hb hw
    (fun i _ => V i) (fun i _ => hchart i) (fun i _ _ _ j _ => hmem i j)
    cut y hy₀ hy₁ hy₂ z hbare D a₁ hweights hkernel hExponent rows columns S hS h hk
    hends (l 0).1.1 (l 0).1.2 c₀ η hc₀ hη hcount l (fun i => !(l i).2) rB rW hrB hrW hf
  have hST (i : Fin (m + 1)) :
      torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i) = ST i :=
    (hpatch i).symm
  have hr' : (fun i => (rows i).1) = occ.blackVertex := funext hr
  have hc' : (fun i => (columns i).1) = occ.whiteVertex := funext hc
  have hLines (Z : Fin (m + 1) → Γ) :
      (∏ i, entry Z 0 ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) =
        contractionCovarianceProduct (entry Z 0) h :=
    (torusFirstStep_contractionCovarianceProduct_eq_selectedLines (entry Z 0) h).symm
  let Z := Fin (m + 1) → Γ
  let X := Fin e → HexCoord
  let mass (p : (Z × Q) × X) :=
    weight (p.1.2, fun i => ↑(p.2 i)) *
      ‖(contractionCovarianceProduct (entry p.1.1 0) h * (planarDet C - planarDet (entry p.1.1 0))) *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w (l i) (!(l i).2)
          (Fin.cons (α := fun _ => HexCoord) (infraredTorusImageEquiv Γ (p.1.2, 0)) p.2 i)
          (p.1.1 (l i).1.1) 0‖
  dsimp only at hp
  have hraw :
      Summable mass ∧ (∑' x, mass x) ≤
        ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
        (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i := by
    simpa only [mass, hST, weight, Function.comp_def, coord, Γm, planarDet,
      ← hr', ← hc', ← hLines, entry, C, cube, cB, cW, K, b, w, Z, Q, X, Γ,
      rowMass, R, B, legMass, row, col, c, n] using hp
  have hvOut (U : support) : Function.Injective (vOut U) :=
    Subtype.val_injective.comp (enum U).injective
  have hU (U : support) : Finset.univ.image (vOut U) = U.val := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact (enum U i).property
    · intro hj
      obtain ⟨i, hi⟩ := (enum U).surjective ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have hsigned := lastMode_movingBBF_diameterWeightedCoordinate_le_fullChart ST K F z cut y
    cB cW b w (fun _ _ => rfl) (fun _ _ => rfl) rows columns occ hr hc S hS h hcompat out hout
    l cD hcD vOut hvOut hU pin (Or.inl hraw.1)
  have hsplit :
      (∑ U, W U * ‖actual U - reference U‖) =
        ∑ U : support, W U.val * ‖actual U.val - reference U.val‖ :=
    lastMode_movingBBFHistory_weightedError_eq_supportSum occ C (exterior ∘ l) S h reference W
      (fun U hU => dite_eq_right hU)
  refine ⟨hsigned.1, ?_⟩
  rw [hsplit]
  have hreference (U : support) : reference U.val = ∑' p, principal U p :=
    dite_eq_left U.property
  simp only [hreference]
  exact hsigned.2.1.trans hraw.2
/-- The estimate with constants chosen for one fast family. -/
theorem lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_of_matchedKernel
    (F : DressedDispersionSourceFastFamily) :
    ∃ a₀ C₀ Cg : ℝ, 0 < a₀ ∧ 0 < C₀ ∧ 0 < Cg ∧
      LastModeMovingCanonicalSignedMassBound F a₀ C₀ Cg := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  exact ⟨a₀, C₀, 3 * (Cfast + 1), hfast.exponent_pos, hfast.column_pos,
    by positivity [hfast.multiplier_nonneg],
    lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_of_matchedKernel_and_fastBounds F hfast⟩

end TiltedIsing.Impl.Transfer
