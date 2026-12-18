-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalSelectedCovariance
public import TiltedIsing.Impl.RG.TorusFirstTreesFatChartEnvelope
import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
import Mathlib.Tactic

/-! # Gram forms of the actual selected patch columns -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers
open scoped InnerProductSpace

/-- The vertex gauge of a cut-open patch is the actual orientation character. -/
theorem torusFirstTrees_localGauge_eq_orientationCharacter (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (x : HexCoord) :
    rgTorusLocalTwistGauge y x = torusFirstStepOrientationCharacter y x := by
  obtain ⟨h₁, h₂⟩ := torusFirstStepOrientationCharacter_generators y hy0 hy1 hy2
  have hx : x = x.1 • ((1, 0) : HexCoord) + x.2 • ((0, 1) : HexCoord) := by
    ext <;> simp
  conv_rhs => rw [hx]
  rw [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow,
    h₁, h₂, hy0, mul_one]
  rfl

/-- The phase at the centre assigned to a selected column. Active columns
carry the gauge at their white centre and complement columns carry the
original white-field normalization at their black centre. -/
noncomputable def torusFirstTreesPhysicalColumnPhase (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) : ℂ :=
  if S.patch j = none then
    torusFirstStepModeGauge y *
      torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (S.black j))
  else torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (S.white j))

/-- The selected-column gauge does not change the Gram vector norm. -/
theorem torusFirstTrees_physicalColumnPhase_norm (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) :
    ‖torusFirstTreesPhysicalColumnPhase y S j‖ = 1 := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold torusFirstTreesPhysicalColumnPhase
  split <;> simp [hg, torusFirstStepOrientationCharacter_norm]

/-- The covariance between an original white row and any selected column
is the corrected Gram form multiplied by the two endpoint phases.
The row may belong to a different input from the column. -/
theorem torusFirstTrees_physicalPatchColumn_eq_correctGram
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (j : Fin n) (z : HexCoord)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p → ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y
    (torusFirstStepModeGauge y *
      ∑ i, rgTorusPatchMatrix ST K i j *
        torusFirstStepActualFastPhysicalValue D.cutoff y
          ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) =
      ((τ (R z))⁻¹ * torusFirstTreesPhysicalColumnPhase y S j) *
        torusFirstStepCorrectGramCovariance D.cutoff Γ τ⁻¹
          (firstNodePatchForm S D.cutoff.weights j) (R (-z)) := by
  classical
  intro Γ τ R ST K
  let g := torusFirstStepModeGauge y
  let G := torusFirstStepFastGridCovariance D.cutoff Γ τ⁻¹
  let f : HexCoord → ℂ := fun x => G (R x) (R (-z))
  let q : Fin n → ℂ := fun i => torusFirstStepActualFastPhysicalValue D.cutoff y
    ((z - S.black i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
  have hτ (x : HexCoord) : τ (R x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hf (i : Fin n) : q i = (τ (R z))⁻¹ * (τ (R (S.black i)) * f (-S.black i)) := by
    have h := torusFirstStep_fastGrid_eq_actualFastPhysicalPair (T := T) D y (S.black i) z
    change f (-S.black i) = (τ (R z) * (τ (R (S.black i)))⁻¹) * q i at h
    rw [h]
    field_simp [hτ]
  have hform :
      torusFirstStepCorrectGramCovariance D.cutoff Γ τ⁻¹
        (firstNodePatchForm S D.cutoff.weights j) (R (-z)) =
        ∑ i, selectedPatchMatrix S D.cutoff.weights i j * f (-S.black i) :=
    torusFirstTrees_fatGridPatchForm_covariance D.cutoff Γ τ⁻¹ S j (R (-z))
  cases hj : S.patch j with
  | none =>
      have hST : ST.patch j = none := hj
      change g * (∑ i, rgTorusPatchMatrix ST K i j * q i) = _
      rw [hform, torusFirstTreesPhysicalColumnPhase, if_pos hj,
        Finset.sum_eq_single j, Finset.sum_eq_single j]
      · simp only [rgTorusPatchMatrix, selectedPatchMatrix, hj, hST, ite_true, one_mul]
        rw [hf]
        change g * ((τ (R z))⁻¹ * (τ (R (S.black j)) * f (-S.black j))) =
          ((τ (R z))⁻¹ * (g * τ (R (S.black j)))) * f (-S.black j)
        ring
      · intro i _ hi
        by_cases hi' : S.patch i = none
        · simp [selectedPatchMatrix, hi', hi]
        · simp [selectedPatchMatrix, hj, hi', Ne.symm hi']
      · simp
      · intro i _ hi
        by_cases hi' : ST.patch i = none
        · simp [rgTorusPatchMatrix, hi', hi]
        · simp [rgTorusPatchMatrix, hST, hi', Ne.symm hi']
      · simp
  | some p =>
      have hc := torusFirstTrees_fatPatchColumn_chartGauge T a b P S hB hW
        D.cutoff.weights y hy0 hy1 hy2 j p hj V hchart (hmem p hj) f
      simp only [torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2] at hc
      change (∑ i, rgTorusPatchMatrix ST K i j * (τ (R (S.black i)) * f (-S.black i))) =
        (g⁻¹ * τ (R (S.white j - honeycombOffset 2))) *
          ∑ i, selectedPatchMatrix S D.cutoff.weights i j * f (-S.black i) at hc
      have hz : S.white j - honeycombOffset 2 = S.white j := by
        rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
      rw [hz, ← hform] at hc
      have hsum :
          (∑ i, rgTorusPatchMatrix ST K i j * q i) =
            (τ (R z))⁻¹ *
              ∑ i, rgTorusPatchMatrix ST K i j * (τ (R (S.black i)) * f (-S.black i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hf]
        ring
      change g * (∑ i, rgTorusPatchMatrix ST K i j * q i) = _
      rw [hsum, hc, torusFirstTreesPhysicalColumnPhase, if_neg (by simp [hj])]
      change g * ((τ (R z))⁻¹ * ((g⁻¹ * τ (R (S.white j))) * _)) =
        ((τ (R z))⁻¹ * τ (R (S.white j))) * _
      field_simp [hg, hτ] <;> ring

/-- Every selected column of a family of cut-open inputs uses the same
finite-grid Hilbert space, with unitary phases at the input slots. The
corrected Gram norm budget is preserved across inputs. -/
theorem torusFirstTrees_actualSelectedCovariance_gram
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (C u : ℝ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γ τ C u W B →
      ∃ (A E : (Σ v, Fin (n v)) → TorusFirstStepCorrectGramSpace Γ τ),
        (∀ i j, torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
          ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) = ⟪A i, E j⟫_ℂ) ∧
        (∀ i, ‖A i‖ = ‖W (torusFirstStepModeCoordinates (-(S i.1).white i.2))‖) ∧
        (∀ j, ‖E j‖ = ‖B (firstNodePatchForm (S j.1) D.cutoff.weights j.2)‖) := by
  classical
  intro Γ τ ST K W B hrep
  let R := torusFirstStepModeCoordinates
  let σ := torusFirstStepOrientationCharacter y
  let z (i : Σ v, Fin (n v)) := (S i.1).white i.2
  let form (j : Σ v, Fin (n v)) := firstNodePatchForm (S j.1) D.cutoff.weights j.2
  let phase (j : Σ v, Fin (n v)) := torusFirstTreesPhysicalColumnPhase y (S j.1) j.2
  refine ⟨fun i => (starRingEnd ℂ ((σ (R (z i)))⁻¹)) • W (R (-z i)),
    fun j => phase j • B (form j), ?_, ?_, ?_⟩
  · intro i j
    let F := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y ((firstTreePatchEnum n).symm i)
    have h := torusFirstTrees_inputColumnMatrix_sum K F j.1 j.2
    simp only [smul_eq_mul] at h
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * F k) = _
    rw [h]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    have hc :
        torusFirstStepModeGauge y * (∑ k, K j.1 k j.2 *
          torusFirstStepActualFastPhysicalValue D.cutoff y
            ((z i - (S j.1).black k : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) =
          ((σ (R (z i)))⁻¹ * phase j) * torusFirstStepCorrectGramCovariance
            D.cutoff Γ τ (form j) (R (-z i)) := by
      by_cases hj : (S j.1).patch j.2 = none
      · exact torusFirstTrees_physicalPatchColumn_eq_correctGram T D (a j.1) (b j.1)
          (P j.1) (S j.1) (hB j.1) (hW j.1) y hy0 hy1 hy2 j.2 (z i) ∅
          (by simp) (by simp [hj])
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hj
        obtain ⟨V₀, hinj, hmem⟩ := hcharts j.1 p
        exact torusFirstTrees_physicalPatchColumn_eq_correctGram T D (a j.1) (b j.1)
          (P j.1) (S j.1) (hB j.1) (hW j.1) y hy0 hy1 hy2 j.2 (z i) V₀ hinj
          (fun q hq k hk => by
            have he : p = q := Option.some.inj (hp.symm.trans hq)
            subst q
            exact hmem k hk)
    calc
      _ = torusFirstStepModeGauge y * (∑ k, K j.1 k j.2 *
          torusFirstStepActualFastPhysicalValue D.cutoff y
            ((z i - (S j.1).black k : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [F, torusFirstTreesPhysicalPatchCovariance, Matrix.of_apply]
        rw [(firstTreePatchEnum n).apply_symm_apply i,
          (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩]
        let π := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
        change K j.1 k j.2 * (torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue
          D.cutoff y (π (z i) - π ((S j.1).black k))) =
          torusFirstStepModeGauge y * (K j.1 k j.2 * torusFirstStepActualFastPhysicalValue
            D.cutoff y (π (z i - (S j.1).black k)))
        rw [map_sub]
        ring
      _ = _ := by rw [hc, hrep.1]; ring
  · intro i
    rw [norm_smul, Complex.norm_conj, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, one_mul]
  · intro j
    rw [norm_smul, torusFirstTrees_physicalColumnPhase_norm, one_mul]

end TiltedIsing.Impl.RG
