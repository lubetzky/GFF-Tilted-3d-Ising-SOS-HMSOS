-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchSupport
import Mathlib.Tactic

/-! # The absorbed patch bound on the original planar tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Weak51
open scoped ENNReal

private theorem sum_sigma_eq_vacuum_fibre
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (i : I) (h : ∀ j, J j → j = i) (f : (Σ j, J j) → ℝ) :
    (∑ z, f z) = ∑ z : J i, f ⟨i,z⟩ := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · intro j _ hj
    exact Finset.sum_eq_zero (fun z _ => (hj (h j z)).elim)
  · simp

private theorem sum_vacuum_trees {X A : Type*} {Y : X → Type*} {T : Finset X}
    {H : (t : X) → Finset (Y t)} [Fintype A] (a : A) (ha : ∀ b : A, b = a)
    (f : (t : X) → Y t → ℝ) (g : (Σ t : T, H t.val × A) → ℝ)
    (h : ∀ (t : T) (v : H t.val), g ⟨t,v,a⟩ = f t.val v.val) :
    (∑ z, g z) = ∑ t ∈ T, ∑ v ∈ H t, f t v := by
  classical
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ t : T, ∑ v : H t.val, f t.val v.val := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single a]
      · exact h t v
      · intro b _ hb
        exact (hb (ha b)).elim
      · simp
    _ = _ := by
      simp only [← Finset.sum_attach (T : Finset X)]
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_attach _ _

private theorem vacuumPlanar_sum_coordinates_eq_history_sum
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (i₀ : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :
    let role := firstTreeChoiceRole colour i₀.1.val
    let bal := i₀.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
    let C' := C.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
    ∑' i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour,
      ‖torusFirstStepBBFCoordinateEntry C a colour id id (fun _ => 0) ∅ i‖ =
    ∑ S ∈ wickSpanningTrees (V := V), ∑ h ∈ compatibleContractionHistories S.toList
      f.blackVertex f.whiteVertex,
      ‖contractionCovarianceProduct C' h‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C'‖ := by
  classical
  intro role bal f C'
  rw [tsum_fintype]
  let I := TorusFirstStepBBFChoice colour
  let J (P : I) :=
    Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {k // k ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex} ×
        (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))
  have onlyChoice (P : I) (j : J P) : P = i₀.1 := by
    apply Subtype.ext
    exact (vacuumPlanar_bbfVacuumChoice_eq_univ (⟨P,j⟩ :
        TorusFirstStepBBFCoordinateIndex (d := 0) a colour)).trans
      (vacuumPlanar_bbfVacuumChoice_eq_univ i₀).symm
  let term (i : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) :=
    ‖torusFirstStepBBFCoordinateEntry C a colour id id (fun _ => 0) ∅ i‖
  calc
    (∑ i, term i) = ∑ x : J i₀.1, term ⟨i₀.1,x⟩ :=
      sum_sigma_eq_vacuum_fibre i₀.1 onlyChoice term
    _ = _ := by
      let ext := i₀.2.2.2
      have he (x : Fin (firstTreeRoleCount role .external) → Fin (2 * 0)) : x = ext := by
        funext j
        exact Fin.elim0 (ext j)
      let T := wickSpanningTrees (V := V)
      let H (S : Finset (ForestPair V)) :=
        compatibleContractionHistories S.toList f.blackVertex f.whiteVertex
      let core (S : Finset (ForestPair V)) (v : ContractionHistory
          (firstTreeRoleCount role .fastBlack) S.toList.length) :=
        ‖contractionCovarianceProduct C' v‖ * ‖outerResidualIntegral S f.blackVertex f.whiteVertex v C'‖
      let summand (j : Σ S : T, H S.val × (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))) :=
        term ⟨i₀.1,j⟩
      have hcore (S : T) (v : H S.val) : summand ⟨S,v,ext⟩ = core S.val v.val :=
        vacuumPlanar_bbfVacuumEntry_norm_eq_history C a colour id id (fun _ => 0) ⟨i₀.1,S,v,ext⟩
      exact sum_vacuum_trees (T := T) (H := H) ext he core summand hcore

/-- The patch cost per vertex is measured in the common configuration
of both original colour blocks. -/
@[expose] noncomputable def vacuumPlanarPatchGramCost {n t : ℕ} {u M : ℝ}
    (P : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  (∏ _i : Fin n, Real.sqrt (1 + u ^ 2 + 2 * M)) *
    ∏ j : Fin n, Real.sqrt ((max 1 ‖B (firstNodePatchForm P w j)‖) ^ 2 + 18 * M)

/-- At a fixed planar tuple and split label, sum the original retained
histories with the determinant of every actual selected patch. The
proof uses the original colour order, for both cutoffs and for tuples
of any size. -/
theorem vacuumPlanar_bbfTuplePatchMass_of_localMass
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w) (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w q‖ ∂(volume.prod volume)) ≤ m) :
    let patch v := vacuumPlanarInputPatch L M (fat v) (P v)
    let words := vacuumBarePlanarWords P
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let f := physicalVacuumNativeLatticeRow F z O j
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
      f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    ENNReal.ofReal ((∑' i : VacuumBarePlanarHistory P,
      ‖torusFirstStepBBFCoordinateEntry C a (fun l => !(label l).2) id id (fun _ => 0) ∅ i‖) *
      ∏ v, ‖(selectedPatchMatrix (patch v).2.2 D.weights).det‖) ≤
      ENNReal.ofReal (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v).2.2 D.weights B) *
        ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine f)
            (P (firstTreeLabelledParent S k)).support (P k.succ).support := by
  classical
  intro patch words a label f C
  by_cases h : Nonempty (VacuumBarePlanarHistory P)
  swap
  · letI noHistory : IsEmpty (VacuumBarePlanarHistory P) := not_nonempty_iff.mp h
    simp
  obtain ⟨i₀⟩ := h
  let role := firstTreeChoiceRole (fun l => !(label l).2) i₀.1.val
  let bal := i₀.1.property
  let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role bal)
  let C' := C.submatrix (firstTreeRoleBlackSlot role bal) (firstTreeRoleWhiteSlot role bal)
  obtain ⟨white,black,hw,hb⟩ := vacuumPlanar_bbfPairedSlots P L M fat i₀
  have hsitew v i := (vacuumPlanarInputPatch_mem_support L M (fat v) (P v) i).1
  have hsiteb v i := (vacuumPlanarInputPatch_mem_support L M (fat v) (P v) i).2
  have H := vacuumPlanar_absorbedHistoryMass_le_supportProducts_of_localMass
    F z O j D hD u W B hGram (fun v => (patch v).2.2) white black
    (fun v => (P v).support) hsitew hsiteb m hm hlocal hmass
  have hvw : (fun i => (white i).1) = g.blackVertex := funext (fun i => (hw i).1)
  have hvb : (fun i => (black i).1) = g.whiteVertex := funext (fun i => (hb i).1)
  have hc : (fun i k =>
      f (torusFirstStepModeCoordinates ((patch (white i).1).2.2.white (white i).2) -
         torusFirstStepModeCoordinates ((patch (black k).1).2.2.black (black k).2))) = C' := by
    funext i k
    have hwi := congrArg Prod.fst (hw i).2
    have hbk := congrArg Prod.fst (hb k).2
    change _ = f (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role bal i)).1 -
      torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role bal k)).1)
    exact congrArg₂ (fun x y => f (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y)) hwi hbk
  dsimp only at H
  rw [hvw, hvb, hc] at H
  rw [vacuumPlanar_sum_coordinates_eq_history_sum C a _ i₀]
  apply H.trans_eq
  congr 2
  let A (_ : Σ v, Fin (patch v).1) := Real.sqrt (1 + u ^ 2 + 2 * m)
  let B' (z : Σ v, Fin (patch v).1) :=
    Real.sqrt ((max 1 ‖B (firstNodePatchForm (patch z.1).2.2 D.weights z.2)‖) ^ 2 + 18 * m)
  change (∏ i, A (white i)) * (∏ j, B' (black j)) = _
  rw [white.prod_comp A, black.prod_comp B', Fintype.prod_sigma, Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  rfl

end TiltedIsing.Impl.RG.Packet3

