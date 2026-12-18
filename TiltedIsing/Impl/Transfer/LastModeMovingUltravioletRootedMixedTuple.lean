-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSourceTuple
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # The signed regular ultraviolet sum with a physical source pin -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

/-- The signed ultraviolet comparison with the actual interaction and
free source factors evaluated on every planar translate. The chosen root
is one physical source cell in the projected vertex. The incidence
factor is exactly `(m + 1) * E.card + 2`, and the free source factor is
`‖exp A_e - 1‖` on its own orbit (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_mixedRootedTuple_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (hT : T ∈ A.tori)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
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
    let words := firstTreePatchWord n
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
    let columns j := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    ∀ (phase coeff : Fin (m + 1) → ℂ), (∀ v, ‖phase v‖ = 1) →
    ∀ (ΦP : ℂ),
    let ΦT := ∏ v, phase v * (coeff v / (K v).det)
    ΦT * (∏ v, ∏ i, torusFirstStepSlotPhase y (patch v) 0 i true *
      torusFirstStepSlotPhase y (patch v) 0 i false) = ΦP →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
              ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
    ∀ (physical : Fin (m + 1) → TorusFirstTreesPlanarInput),
    ∀ (hsupport : ∀ v, rgPlanarPatternSupportFinset (p v).1 = (physical v).support),
    ∀ (E : Finset TorusFirstTreesPlanarSourceEdge) (Aₑ : E → ℂ) (ρ : ℝ),
    0 ≤ ρ → (∀ f, ‖Aₑ f‖ ≤ ρ) →
    Function.Injective (fun f : E => rgPlanarEdgeOrbit T f.val.val) →
    let Vₑ := E.biUnion (fun e => {e.val.1, e.val.2})
    let marks := Vₑ.image Prod.fst
    (∀ u ∈ marks, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * A.shapeConstant)) →
    let hiₚ (v : Fin (m + 1)) :
        Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((physical v).support : Set HexVertex) :=
      by simpa only [← hsupport v] using hi v
    let q v := (physical v).project T (hiₚ v)
    let Aₜ (B : E → ℂ) := torusFirstTreesProjectedSource T E B
    let src (B : E → ℂ) := ∏ v, (q v).elim
      (fun P => rgTorusPatternSourceMultiplier P (Aₜ B)) (fun e => Complex.exp (Aₜ B e) - 1)
    let source := src Aₑ - src 0
    let sourceCost v := (q v).elim (fun P => Real.exp (ρ * P.val.card))
      (fun e => ‖Complex.exp (Aₜ Aₑ e) - 1‖)
    let pLift (Z : RootedLift) v := lastModeUVTranslateInput (Z.val v).val (physical v)
    let V (Z : RootedLift) := Finset.univ.biUnion (fun v => (pLift Z v).support)
    let embedded (Z : RootedLift) :=
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) ((V Z).image Prod.fst : Set HexCoord)
    let transported (Z : RootedLift) := if embedded Z then
      ∑' t : rgPeriodLattice T.basis,
        (lastModeUVCommonPeriodSource (pLift Z) E Aₑ t.val -
          lastModeUVCommonPeriodSource (pLift Z) E 0 t.val)
      else 0
    ∀ (d : ℕ) (c₀ η : ℝ), 0 < c₀ → 0 < η →
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let budget v := lastMode_movingVacuumNodeBudget (patch v) (coeff v) (K v).det c₀ B₀ (2 * a + η)
    let support v := (firstTreePatchSupport (patch v)).image
      (quotientHex (torusFirstStepModePeriodLattice T))
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) u v
    let histories (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex
    let torus := (source * ΦT * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
      torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0) /
        ((m + 1).factorial : ℂ)
    let planar (Z : RootedLift) :=
      (transported Z * ΦP * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
        torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0) /
          ((m + 1).factorial : ℂ)
    Summable planar ∧ ENNReal.ofReal ‖torus - ∑' Z, planar Z‖ ≤
      ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        (ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * E.card + 2) * firstTreePatternTupleWeight support
          (fun v => ENNReal.ofReal (sourceCost v * budget v)) edge id / ((m + 1).factorial : ℝ≥0∞)) := by
  intro Cg a ha haa Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q' counts hbal f vacuum rows columns
    w ST K C phase coeff hphase ΦP ΦT hpref root x cells hx RootedLift CP
    physical hsupport E Aₑ ρ hρ hA hE Vₑ marks hmarks hiₚ q Aₜ src source sourceCost pLift V
    embedded transported d c₀ η hc₀ hη B₀ budget support edge histories torus planar
  let I := ((m + 1 : ℕ) : ℝ) * E.card + 2
  have hI : 1 ≤ I := by
    dsimp only [I]
    linarith [mul_nonneg (Nat.cast_nonneg (m + 1) : 0 ≤ ((m + 1 : ℕ) : ℝ))
      (Nat.cast_nonneg E.card : 0 ≤ (E.card : ℝ))]
  have hsource₀ (v : Fin (m + 1)) : 0 ≤ sourceCost v := by
    unfold sourceCost
    cases q v with
    | inl P => exact Real.exp_nonneg _
    | inr e => exact norm_nonneg _
  have hsource : ‖source‖ ≤ ∏ v, sourceCost v :=
    (lastMode_movingVacuum_centeredSource_le_of_injectiveSources T E Aₑ ρ hρ hA hE physical hiₚ).1
  have hpoint (Z : RootedLift) :=
    lastModeUVCommonPeriodSource_transport T E Aₑ ρ hρ hA hE (pLift Z)
      (fun v => lastModeUVTranslateInput_injOn T (Z.val v) (physical v) (hiₚ v)) (embedded Z)
  have hproj (Z : RootedLift) (v : Fin (m + 1)) :
      (lastModeUVTranslateInput (Z.val v).val (physical v)).project T
        (lastModeUVTranslateInput_injOn T (Z.val v) (physical v) (hiₚ v)) = q v :=
    lastModeUVTranslateInput_project T (Z.val v) (physical v) (hiₚ v)
  have habs (Z : RootedLift) : ‖source - transported Z‖ ≤ I * ∏ v, sourceCost v := by
    have H := (hpoint Z).2.1
    simpa only [pLift, hproj] using H
  have hV (Z : RootedLift) : (V Z).image Prod.fst =
      witnessFirstStepPlanarVacuumCells
        ⟨m, fun v => firstBulkInputTranslation (Z.val v).val (p v)⟩ := by
    rw [lastMode_movingVacuumCells_independentTranslation]
    unfold V
    rw [Finset.biUnion_image]
    apply Finset.biUnion_congr rfl
    intro v _
    simp only [pLift, lastModeUVTranslateInput_support, ← hsupport, Finset.image_image]
    rfl
  have hshort (Z : RootedLift) (hgood :
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((witnessFirstStepPlanarVacuumCells ⟨m, fun v => firstBulkInputTranslation (Z.val v).val (p v)⟩
          ∪ marks : Finset HexCoord) : Set HexCoord)) : source = transported Z := by
    rw [← hV Z, ← Finset.image_union] at hgood
    have hV' : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (↑(V Z ∪ Vₑ) : Set HexVertex) := by
      intro a ha b hb he
      exact Prod.ext (hgood (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
        (congrArg Prod.fst he)) ((quotientHex_eq_iff _ _ _).mp he).2
    have hin : ∀ v, (pLift Z v).support ⊆ V Z ∪ Vₑ := fun v a ha =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ha⟩)
    have hVₑ : ∀ e ∈ E, e.val.1 ∈ V Z ∪ Vₑ ∧ e.val.2 ∈ V Z ∪ Vₑ := by
      intro e he
      exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩),
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩
    have he : embedded Z := by
      unfold embedded
      exact hgood.mono (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_left))
    simpa only [pLift, hproj] using (hpoint Z).2.2 (V Z ∪ Vₑ) hin hVₑ hV' he
  exact lastMode_movingVacuum_rootedTuple_le_of_sourceTransport F hfast a ha haa A hT
    L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight hkernel hexponent
    phase coeff hphase ΦP hpref root x hx marks hmarks source transported sourceCost
    I hsource₀ hsource hI habs hshort d c₀ η hc₀ hη

end TiltedIsing.Impl.Transfer
