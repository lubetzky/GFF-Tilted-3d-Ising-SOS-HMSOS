-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareLineMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOutputMass
import TiltedIsing.Impl.RG.FirstTreesCumulantSupport
import Mathlib.Tactic

/-! # Bare field mass over contraction histories at a fixed choice -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- Every emitted assignment giving the specified output coordinate has
exactly that degree, including when the same mode label is used in
several slots. -/
theorem physicalFieldBare_emittedAssignment_eq_zero_of_degree_ne
    {d t : ℕ} (v : Fin t → GeneratorSpace d) (a : Fin t → Fin (2*d))
    (out : Finset (Fin (2*d))) (h : t ≠ out.card) :
    (∏ j, v j (a j)) * (monomialBasis d).coord out
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (a j) 1)) = 0 := by
  let K := ∑ j, ‖v j (a j)‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hv j : ‖v j (a j)‖ ≤ K := Finset.single_le_sum (f := fun k => ‖v k (a k)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  apply norm_le_zero_iff.mp
  apply (torusFieldOutgoingAssignment_norm_le v a out hK hv).trans
  rw [if_neg]
  intro ⟨hi,he⟩
  apply h
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

private theorem tsum_choiceFibre_le_using_endpoint
    {V A : Type*} [Fintype V] [LinearOrder V] [Fintype A] {q : ℕ}
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) (det cost E F : ℝ)
    (hNonneg : 0 ≤ cost * E * F) :
    let T := {S : Finset (ForestPair V) // S ∈ wickSpanningTrees}
    let H (S : T) := {h // h ∈ compatibleContractionHistories S.val.toList b w}
    ∀ (mass : (Σ S, H S × A) → ℝ),
      (∀ S (h : H S), (∑ a : A, mass ⟨S,h,a⟩) * det ≤
        ‖contractionCovarianceProduct C h.val‖ * (cost * E * F)) →
      (∑' x, mass x) * det ≤ cost * (firstTreeEndpointSum b w C * E) * F := by
  intro T H mass h
  let X := wickSpanningTrees (V := V)
  let g (S : Finset (ForestPair V)) := (S.toList.map fun e => firstTreeEdgeWeight e b w C).prod
  let R := cost * E * F
  have hTree (S : T) : (∑' z : H S × A, mass ⟨S,z⟩) * det ≤ g S.val * R := by
    let Y := compatibleContractionHistories S.val.toList b w
    let k (j : ContractionHistory q S.val.toList.length) := ‖contractionCovarianceProduct C j‖
    have hs : Summable (fun z : H S × A => mass ⟨S,z⟩) := Summable.of_finite
    rw [hs.tsum_prod, ← tsum_mul_right]
    calc
      _ ≤ ∑' v : H S, k v.val * R := Summable.tsum_le_tsum
        (fun v => by rw [tsum_fintype]; exact h S v) Summable.of_finite Summable.of_finite
      _ = (∑' v : Y, k v.val) * R := tsum_mul_right
      _ = (∑ v ∈ Y, k v) * R := by rw [tsum_fintype, Finset.sum_coe_sort Y k]
      _ ≤ _ := mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le S.val.toList b w C) hNonneg
  have hs : Summable mass := Summable.of_finite
  rw [hs.tsum_sigma, ← tsum_mul_right]
  calc
    _ ≤ ∑' S : T, g S.val * R := Summable.tsum_le_tsum hTree Summable.of_finite Summable.of_finite
    _ = (∑' S : X, g S.val) * R := tsum_mul_right
    _ = (∑ S ∈ X, g S) * R := by rw [tsum_fintype, Finset.sum_coe_sort X g]
    _ = _ := by
      change firstTreeEndpointSum b w C * R = cost * (firstTreeEndpointSum b w C * E) * F
      unfold R
      ac_rfl

private theorem ofReal_choiceFibre_le {mass cost p F : ℝ} {trees : ℝ≥0∞}
    (hCost : 0 ≤ cost) (hp : 0 ≤ p) (hmass : mass ≤ cost * p * F)
    (hs : ENNReal.ofReal p ≤ trees) :
    ENNReal.ofReal mass ≤ ENNReal.ofReal cost * trees * ENNReal.ofReal F := by
  refine (ENNReal.ofReal_le_ofReal hmass).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hCost hp),ENNReal.ofReal_mul hCost]
  exact mul_le_mul' (mul_le_mul' le_rfl hs) le_rfl

/-- A mismatched output degree removes the entire weighted term. -/
theorem physicalFieldBareWeightedCoordinateMass_eq_zero_of_degree_ne
    {V : Type*} [Fintype V] [LinearOrder V] {N d : ℕ}
    (C Cw : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (wave : Fin N → GeneratorSpace d)
    (out : Finset (Fin (2*d))) (i : TorusFirstStepBBFCoordinateIndex a colour (d := d))
    (h : firstTreeRoleCount (firstTreeChoiceRole colour i.1.val) .external ≠ out.card) :
    physicalFieldBareWeightedCoordinateMass C Cw a colour wave out i = 0 := by
  unfold physicalFieldBareWeightedCoordinateMass
  dsimp only
  rw [physicalFieldBare_emittedAssignment_eq_zero_of_degree_ne
    (fun l => wave (firstTreeRoleExternalSlot _ i.1.property l)) _ out h, norm_zero, mul_zero]

/-- At a fixed balanced choice, sum the emitted labels, then the
compatible histories of each tree. The only cost that still depends
on the choice is whether its emitted degree agrees with the requested
coordinate. The propagated weight on each line is paid by the physical
support tree. -/
theorem physicalFieldBarePlanar_weightedChoiceFibre_le
    {C₀ : FirstStepFamilyConstants} {r : ℕ} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel S.member x =
      dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights S.member
      (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (hJet : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (out : Finset (Fin (2*G.modes))) (hOut : out.Nonempty) (weighted : HexCoord → ℂ)
    (s : TorusFirstStepBBFChoice (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) l).2)) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) s.val
    let N := Fintype.card (FirstTreeInputSlot words)
    let C : Matrix (Fin N) (Fin N) ℂ := fun i k =>
      physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    let Cw : Matrix (Fin N) (Fin N) ℂ := fun i k =>
      weighted (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    let mass (i : PhysicalFieldBarePlanarHistory P G.modes) :=
      physicalFieldBareWeightedCoordinateMass C Cw a (fun l => !(label l).2)
        (physicalFieldBarePlanarRetainedWave G S O j ∘ label) out i
    let K := 2 / Real.sqrt (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)
    let treeMass := ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
      ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine weighted)
        (P (firstTreeLabelledParent S k)).support (P k.succ).support
    ENNReal.ofReal ((∑' h, mass ⟨s,h⟩) * (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖)) ≤
      ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
        treeMass *
        ENNReal.ofReal (if firstTreeRoleCount role .external = out.card then
          (out.card.factorial : ℝ) * K^out.card * Real.exp (out.card : ℝ) else 0) := by
  intro patch words a label role N C Cw mass K treeMass
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role s.property)
  let t := firstTreeRoleCount role .external
  let SB := firstTreeRoleBlackSlot role s.property
  let SW := firstTreeRoleWhiteSlot role s.property
  let B' := Cw.submatrix SB SW
  let Dpatch := ∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖
  let cost := ∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B
  have hCost : 0 ≤ cost := by unfold cost vacuumPlanarPatchGramCost; positivity
  let A := Fin t → Fin (2*G.modes)
  obtain ⟨i₀,_⟩ := hOut
  let a₀ : A := fun _ => i₀
  let Trees := {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees}
  let H (S : Trees) := {h // h ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex}
  let lineMass (S : Trees) (h : H S) := ‖contractionCovarianceProduct B' h.val‖
  by_cases hd : t = out.card
  · let F := (out.card.factorial : ℝ) * K^out.card * Real.exp (out.card : ℝ)
    have hF : 0 ≤ F := by unfold F K; positivity
    have hExp : Real.exp ((t : ℝ) + 2*r) = Real.exp (out.card : ℝ) * Real.exp (2*r) := by
      rw [hd, Real.exp_add]
    let P₀ := firstTreeEndpointSum f.blackVertex f.whiteVertex B'
    have hFibre (S' : Trees) (h : H S') :
        (∑ b : A, mass ⟨s,S',h,b⟩) * Dpatch ≤ lineMass S' h * (cost * Real.exp (2*r) * F) := by
      have hBound := physicalFieldBarePlanar_weightedAssignmentMass_mul_patchDet_le G S O j D hD u W B hGram
        L M fat P m hm hlocal hmass hJet ⟨s,S',h,a₀⟩ out weighted
      have hBound' : (∑ b : A, mass ⟨s,S',h,b⟩) * Dpatch ≤
          cost * Real.exp ((t : ℝ) + 2*r) * lineMass S' h * (out.card.factorial : ℝ) * K^out.card :=
        hBound
      refine hBound'.trans_eq ?_
      rw [hExp]
      unfold F
      ac_rfl
    have hTotal := tsum_choiceFibre_le_using_endpoint (V := Fin (r+1)) (A := A)
      f.blackVertex f.whiteVertex B' Dpatch cost (Real.exp (2*r)) F
      (mul_nonneg (mul_nonneg hCost (Real.exp_nonneg _)) hF) (fun h => mass ⟨s,h⟩) hFibre
    have hSupport : ENNReal.ofReal (P₀ * Real.exp (2*r)) ≤ treeMass :=
      physicalFieldBarePlanar_choiceEndpointSum_le_supportProducts P L M fat s weighted
    have hNonneg : 0 ≤ P₀ * Real.exp (2*r) :=
      mul_nonneg (firstTreeEndpointSum_nonneg _ _ _) (Real.exp_nonneg _)
    have hdegree : firstTreeRoleCount role .external = out.card := hd
    rw [if_pos hdegree]
    exact ofReal_choiceFibre_le hCost hNonneg hTotal hSupport
  · have hz (i : (Σ S', H S' × A)) : mass ⟨s,i⟩ = 0 :=
      physicalFieldBareWeightedCoordinateMass_eq_zero_of_degree_ne C Cw a _ _ out ⟨s,i⟩ hd
    simp only [hz, tsum_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le

end TiltedIsing.Impl.RG.Packet3

