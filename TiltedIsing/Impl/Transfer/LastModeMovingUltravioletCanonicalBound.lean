-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedBound
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # The signed winding estimate on the canonical projected input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann
open scoped Classical

/-- Apply the moving signed forest estimate on the regular canonical
projected patches. The cut, ranges and neighbour charts come from the
input size bound, and the root is an actual prescribed cell of the
input footprint (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_canonicalSignedDefect_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    ∀ {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    ∀ {d : ℕ} (word : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + 0)),
    (∀ i, (rows i).1 = word.blackVertex i) →
    (∀ j, (columns j).1 = word.whiteVertex j) →
    ContractionHistoryCompatible S.toList word.blackVertex word.whiteVertex h →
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
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let c j := contractionResidualWhite h (finCongr hk j)
    ∀ (root : Fin (m + 1)) (j₀ : Fin (n root)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
      (k + 1 : ℝ) ≤ ∑ i, (rgPlanarPatternSize (p i).1 : ℝ) →
      let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (k + 1)) :=
        if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
        x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
          (fun v => v + (Z root).val) cells}
      let planar (Z : RootedLift) :=
        torusFirstStepBBFCoordinateSummand (d := d) word (entry Z.val 0) Fin.elim0 ∅ S h Fin.elim0
      let torus := torusFirstStepBBFCoordinateSummand (d := d) word C Fin.elim0 ∅ S h Fin.elim0
      let rowMass (i : Fin S.toList.length) :=
        ∑' γ : torusFirstStepModePeriodLattice T,
          let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
            torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
          firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
      Summable planar ∧
        ‖torus - ∑' Z, planar Z‖ ≤
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
            ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i).1 : ℝ))) *
          (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hbound := lastMode_movingRegularForest_signedDefect_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare ι C₁ D a₁ hweight
    hkernel hExponent n patch q k rows columns S hS h hk d word hr hc hcompat
    ST K C entry row col c root j₀ x cells hx c₀ η hc₀ hη hcount R B RootedLift planar torus rowMass
  let P i := torusFirstTrees_projectPlanarPattern T (p i).1 (hi i)
  have hcut i := lastMode_movingVacuum_canonicalPatch_eq_cutOpen_of_small A hT L M
    (p i) (hi i) (hsmall i)
  choose u v hB hW _hpatch using hcut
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
  have hmem i l : (patch i).black l ∈ V i ∧ (patch i).white l ∈ V i :=
    ⟨Finset.mem_image.mpr ⟨_, hb i l, rfl⟩, Finset.mem_image.mpr ⟨_, hw i l, rfl⟩⟩
  have hcell : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord) :=
    (hchart root).mono Set.subset_union_left
  exact hbound a ha haa A hT P (fun i => (p i).1) u v patch hB hW hb hw
    (fun i _ => V i) (fun i _ => hchart i) (fun i _ _ _ l _ => hmem i l)
    cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight hkernel hExponent rows columns S hS h hk
    (d := d) word hr hc hcompat root j₀ cells x hcell hx c₀ η hc₀ hη hcount

end TiltedIsing.Impl.Transfer
