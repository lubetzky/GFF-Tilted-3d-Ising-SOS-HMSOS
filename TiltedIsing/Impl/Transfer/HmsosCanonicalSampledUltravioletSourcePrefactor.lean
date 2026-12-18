-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
import Mathlib.Tactic

/-! # The finite-source prefactor in a regular sampled ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped BigOperators Classical

/-- The selected chart for an ultraviolet source endpoint. A free source
uses the thin chart of its one physical edge. Its activity still comes
from the free-source coefficient. Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def hmsosSampledUVSourceChart : FirstSourceCombinedInput → FirstTreeCanonicalInput
  | .inl p => p
  | .inr e => (firstSourceFreePattern e, false)

private theorem sampledUVFreePattern_edges (e : FirstSourceEdge) :
    rgPlanarPatternEdges (firstSourceFreePattern e) =
      {(blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2))} := by
  ext edge
  simp [rgPlanarPatternEdges, firstSourceFreePattern]

private theorem sampledUVIdentitySupport_singletons (e : FirstSourceEdge) {B W : Finset HexCoord}
    (hBW : B.card = W.card) (hb : B = {e.1}) (hw : W = {honeycombNeighborCoord e.1 e.2}) :
    (⟨B.card, 0, selectedPatchIdentitySupport B W hBW⟩ : Σ n t, SelectedPatchSupport n t) =
      ⟨1, 0, firstSourceFreePatch e⟩ := by
  subst B
  subst W
  let S : SelectedPatchSupport 1 0 :=
    selectedPatchIdentitySupport {e.1} {honeycombNeighborCoord e.1 e.2} hBW
  have hBlack : S.black = (firstSourceFreePatch e).black := by
    funext i
    exact Finset.mem_singleton.mp ((selectedPatchCoordinateEnumeration {e.1}) i).property
  have hWhite : S.white = (firstSourceFreePatch e).white := by
    funext i
    exact Finset.mem_singleton.mp ((selectedPatchCoordinateEnumeration
      {honeycombNeighborCoord e.1 e.2}) (Fin.cast hBW i)).property
  have hPatch : S.patch = (firstSourceFreePatch e).patch := rfl
  change (⟨1, 0, S⟩ : Σ n t, SelectedPatchSupport n t) = _
  apply congrArg (fun U : SelectedPatchSupport 1 0 => (⟨1, 0, U⟩ : Σ n t, SelectedPatchSupport n t))
  generalize hS : S = U at hBlack hWhite hPatch ⊢
  cases U
  congr

/-- The physical free-source patch and its one-edge canonical chart have
the same black and white coordinates and the same identity transform.
Thus the selected rows of the sampled fast matrix can use the canonical
chart on both branches of the source carrier. Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. -/
theorem hmsosSampledUVSourceChart_data (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) :
    firstTreeCanonicalInputData L M (hmsosSampledUVSourceChart p) =
      firstSourceCombinedData L M p := by
  cases p with
  | inl p => rfl
  | inr e =>
    let Q := firstNodePattern (firstSourceFreePattern e)
    have hQ : Q.edges = {(e.1, honeycombNeighborCoord e.1 e.2)} := by
      have hAnchor : tileBlackAnchor
          (blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2)) = e.1 := rfl
      simp only [Q, firstNodePattern, sampledUVFreePattern_edges, Finset.image_singleton,
        firstNodeOrientEdge, hAnchor, edgeOrientation_blackNeighbor]
    have hb : Q.black = {e.1} := by simp [SelectedPatchPattern.black, hQ]
    have hw : Q.white = {honeycombNeighborCoord e.1 e.2} := by
      simp [SelectedPatchPattern.white, hQ]
    change (⟨Q.black.card, 0, selectedPatchIdentitySupport Q.black Q.white
      ((selectedPatchPattern_black_card Q).trans (selectedPatchPattern_white_card Q).symm)⟩ :
      Σ n t, SelectedPatchSupport n t) = ⟨1, 0, firstSourceFreePatch e⟩
    exact sampledUVIdentitySupport_singletons e _ hb hw

private theorem sampledUVSourceCoefficient_twist
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (J : Finset FirstSourceEdge) (B : FirstSourceEdge → ℂ) (p : FirstSourceCombinedInput) :
    firstSourceCombinedCoefficient Q w y A J B p =
      firstSourceCombinedCoefficient Q w (fun _ => 1) A J B p *
        ∏ e ∈ rgPlanarPatternEdges (hmsosSampledUVSourceChart p).1, y (edgeOrientation e.1 e.2) := by
  cases p with
  | inl p =>
    simp only [firstSourceCombinedCoefficient, hmsosSampledUVSourceChart,
      firstTreeCanonicalInputCoefficient_twist Q w y p, mul_assoc]
  | inr e =>
    by_cases he : e ∈ J
    · simp only [firstSourceCombinedCoefficient, he, ite_true, hmsosSampledUVSourceChart,
        sampledUVFreePattern_edges, Finset.prod_singleton, firstSourceFreeCoefficient,
        rgPlanarBerezinEdgeCoefficient, edgeOrientation_blackNeighbor]
      ring
    · simp [firstSourceCombinedCoefficient, he]

/-- Removing the selected patch determinant and its slot phases from a
regular physical source input gives the original planar coefficient.
The identity includes the free quadratic edge coefficient with its
actual (e^A-1) factor. It holds for all amplitudes and unit twists.
Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourcePrefactor_eq
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstSourceCombinedInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart p).1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize (hmsosSampledUVSourceChart p).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (A : (HexVertex × HexVertex) → ℂ) (J : Finset FirstSourceEdge) (B : FirstSourceEdge → ℂ) :
    let p' := hmsosSampledUVSourceChart p
    let Sc := (firstTreeCanonicalInputData L M p').2.2
    let ST := torusFirstStepCanonicalProjectedPatch T L M p' hi
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    (firstSourceCombinedCoefficient Q w y A J B p / K.det) *
        (∏ i, torusFirstStepSlotPhase y Sc 0 i true * torusFirstStepSlotPhase y Sc 0 i false) =
      firstSourceCombinedCoefficient Q w (fun _ => 1) A J B p / (selectedPatchMatrix Sc w).det := by
  intro p' Sc ST K
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small F T hT L M p' hi hsmall
    w y hy0 hy1 hy2
  have hIP := torusFirstStep_canonicalInput_slotPhase_edgeTwist L M p' y hy0 hy1 hy2
  dsimp only at hK hIP
  have hμ : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hloc (x : HexCoord) : rgTorusLocalTwistGauge y x ≠ 0 := by
    rw [torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2]
    exact norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  refine torusFirstStep_coefficientPhase_aux _ _ _ _ _ _ _ _ hK ?_ ?_
    (sampledUVSourceCoefficient_twist Q w y A J B p) hIP
  · intro i
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero (inv_ne_zero hμ) (inv_ne_zero (hloc _))
  · intro j
    split_ifs
    · exact one_ne_zero
    · exact hloc _

set_option backward.isDefEq.respectTransparency false in
/-- The signed product of regular input prefactors, with the zero-lift
slot phases, transports the physical sourced tuple to its planar chart.
The same formula applies at zero amplitude. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceTuplePrefactor_eq
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (hmsosSampledUVSourceChart (p v)).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (A : (HexVertex × HexVertex) → ℂ) (J : Finset FirstSourceEdge) (B : FirstSourceEdge → ℂ) :
    let p' v := hmsosSampledUVSourceChart (p v)
    let n v := (firstTreeCanonicalInputData L M (p' v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p' v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let φ v := firstTreeCanonicalWordPhase L M (p' v)
    let α v := firstSourceCombinedCoefficient Q w y A J B (p v)
    let α₀ v := firstSourceCombinedCoefficient Q w (fun _ => 1) A J B (p v)
    (∏ v, ((-1 : ℂ) ^ n v * φ v) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p' v).1 * α v) / (K v).det)) *
      (∏ v, ∏ i, torusFirstStepSlotPhase y (Sc v) 0 i true *
        torusFirstStepSlotPhase y (Sc v) 0 i false) =
      ∏ v, φ v * (α₀ v / (selectedPatchMatrix (Sc v) w).det) := by
  intro p' n Sc K φ α α₀
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h := hmsosSampledUVSourcePrefactor_eq F T hT Q L M (p v) (hi v) (hsmall v) w y
    hy0 hy1 hy2 A J B
  dsimp only at h
  have hn : n v = rgPlanarPatternSize (p' v).1 := firstTreeCanonicalInputData_size L M (p' v)
  have hsign : (-1 : ℂ) ^ n v * (-1 : ℂ) ^ rgPlanarPatternSize (p' v).1 = 1 := by
    rw [hn, ← pow_add, ← two_mul, pow_mul]
    norm_num
  let phase := ∏ i, torusFirstStepSlotPhase y (Sc v) 0 i true *
    torusFirstStepSlotPhase y (Sc v) 0 i false
  change ((-1 : ℂ) ^ n v * φ v) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p' v).1 * α v) / (K v).det) * phase = _
  calc
    _ = ((-1 : ℂ) ^ n v * (-1 : ℂ) ^ rgPlanarPatternSize (p' v).1) *
        (φ v * (α v / (K v).det * phase)) := by ring
    _ = _ := by
      change α v / (K v).det * phase = α₀ v / (selectedPatchMatrix (Sc v) w).det at h
      rw [hsign, h, one_mul]

end TiltedIsing.Impl.Transfer

end
