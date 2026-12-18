-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordPointwiseRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionWindowDictionary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeLimit
import Mathlib.Tactic

/-! # Signed exhaustion under the expanded all-word correction envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

/-- The expanded correction envelope controls the total signed native
input throughout any pointwise exhaustion. Every actual carry, self
and branching root uses its original labelled source allocation. -/
theorem allWord_correctedInput_tendsto_of_rootEnvelope
    {p : Fin 2 → ℝ × ℝ} {gc : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing gc s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    {I : Type*} {l : Filter I} (K : I → SourceWord → Raw) (U B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ s))
    (hK : ∀ V w n a x, ‖K V w n a x‖ ≤ ‖B w n a x‖)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hlim : ∀ w n a x, Tendsto (fun V => K V w n a x) l (𝓝 (U w n a x)))
    (w : SourceWord) (k : ℕ) (a : Fin (k+2) → JetLeg) (x : Fin (k+2) → Pt)
    (hRoot : Summable (vacuumPlanarCorrectionRootEnvelope gc B w (k+2) a x)) :
    let C := vacuumPlanarCorrectedCoefficientEnvelope gc B
    (∀ V, ‖orderedField gc (K V) w (k+2) a x‖ ≤ ‖C w (k+2) a x‖) ∧
      Tendsto (fun V => orderedField gc (K V) w (k+2) a x) l
        (𝓝 (orderedField gc U w (k+2) a x)) := by
  intro C
  let M := vacuumPlanarCorrectionRootEnvelope gc B w (k+2) a x
  let f (V : I) (i : OrderedFieldRoot) := orderedFieldRoot gc (K V) w i (k+2) a x
  let g (i : OrderedFieldRoot) := orderedFieldRoot gc U w i (k+2) a x
  have hRow (i : OrderedFieldRoot) :=
    allWord_orderedFieldRoot_limit_of_relativeSectors G hρ K U B hB hSector
      hK hU hlim w (k+2) a x i
  have hAbs (V : I) : Summable (fun i => ‖f V i‖) :=
    hRoot.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (hRow i).1 V)
  have hEnd := (allWord_correctionRoots_hasSum_of_relativeMass G hρ B U hB hSector hU w k a x hRoot).1
  have hEq (V : I) : orderedField gc (K V) w (k+2) a x = ∑' i, f V i :=
    orderedField_eq_tsum_roots_of_summable gc (K V) w (k+2) a x (hAbs V)
  refine ⟨fun V => ?_,?_⟩
  · rw [hEq V]
    exact (norm_tsum_le_tsum_norm (hAbs V)).trans
      (((hAbs V).tsum_le_tsum (fun i => (hRow i).1 V) hRoot).trans (by
        simp only [C,vacuumPlanarCorrectedCoefficientEnvelope,Complex.norm_real]
        exact Real.le_norm_self _))
  · have h := tendsto_tsum_of_dominated_convergence hRoot (fun i => (hRow i).2)
      (Eventually.of_forall fun V i => (hRow i).1 V)
    rw [← orderedField_eq_tsum_roots_of_summable gc U w (k+2) a x hEnd] at h
    simpa only [hEq] using h

/-- Spatial exhaustion at fixed outer window uses the same majorant
over image tuples and individual native vacuum histories at all finite
sections. The two spatial restrictions disappear in the resulting sum. -/
theorem allWord_nativeSectionVacuumRows_tendsto_of_rootEnvelope
    {p : Fin 2 → ℝ × ℝ} {gc : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing gc s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw) (T : RGTorusShape)
    {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ s))
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖B w n a x‖)
    (hRoot : ∀ w k a x, Summable (vacuumPlanarCorrectionRootEnvelope gc B w (k+2) a x)) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let word (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let R := Γ × BulkVacuumRowIndex (m+1)
    let C := vacuumPlanarCorrectedCoefficientEnvelope gc B
    let UV V := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    let row (F : SourceWord → Raw) (i : R) :=
      let owner (j : Fin (word i.1).length) := i.2.2.2.1 (Fin.cast List.length_ofFn j)
      bulkVacuumBBFRow g F (word i.1) ⟨i.2.1,i.2.2.1,owner,i.2.2.2.2⟩
    Summable (fun i : R => ‖row C i‖) →
    (∀ V, Summable (fun i : R => ‖row (UV V) i‖)) ∧
    Tendsto (fun V : Finset Pt => ∑' i : R, row (UV V) i) atTop
      (𝓝 (∑' i : R, row (orderedField gc U) i)) := by
  intro Γ word R C UV row hMass
  have hRestrict (V : Finset Pt) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖vacuumPlanarSpatialRestrict V U w n a x‖ ≤ ‖B w n a x‖ := by
    unfold vacuumPlanarSpatialRestrict
    split
    · exact hU _ _ _ _
    · simpa only [norm_zero] using norm_nonneg (B w n a x)
  have hWord (w : SourceWord) (k : ℕ) (a : Fin (k+2) → JetLeg) (x : Fin (k+2) → Pt) :=
    allWord_correctedInput_tendsto_of_rootEnvelope G hρ (fun V => vacuumPlanarSpatialRestrict V U)
      U B hB hSector hRestrict hU (vacuumPlanarSpatialRestrict_tendsto U) w k a x (hRoot w k a x)
  let mask (F : SourceWord → Raw) : SourceWord → Raw :=
    fun w n a x => if 2 ≤ n then F w n a x else 0
  have hRow (F : SourceWord → Raw) (i : R) :
      row (mask F) i = row F i := by
    rcases i with ⟨γ,r,d,owner,z,h⟩
    dsimp only [row,bulkVacuumBBFRow]
    congr 2
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    unfold sourceRGRawMaskedInput
    split
    · apply ite_eq_left
      rw [d.length i]
      omega
    · rfl
  have hLim (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun V => mask (UV V) w n a x) atTop (𝓝 (mask (orderedField gc U) w n a x)) := by
    by_cases hn : 2 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
      simp only [mask,ite_eq_left hn]
      apply (hWord w k a x).2.congr'
      filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with V hV
      exact (ite_eq_left (fun j => hV (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm
    · simpa only [mask,ite_eq_right hn] using (tendsto_const_nhds :
        Tendsto (fun _ : Finset Pt => (0 : ℂ)) atTop (𝓝 0))
  have hDom (V : Finset Pt) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖mask (UV V) w n a x‖ ≤ ‖C w n a x‖ := by
    by_cases hn : 2 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
      simp only [mask,ite_eq_left hn,UV,vacuumPlanarSpatialRestrict]
      split
      · exact (hWord w k a x).1 V
      · simpa only [norm_zero] using norm_nonneg (C w (k+2) a x)
    · simp [mask,hn]
  have hBound (V : Finset Pt) (i : R) :
      ‖row (UV V) i‖ ≤ ‖row C i‖ := by
    rw [← hRow (UV V) i]
    exact bulkVacuumBBFRow_norm_le_of_coefficients g _ C (word i.1) _ (hDom V)
  refine ⟨fun V => hMass.of_nonneg_of_le (fun _ => norm_nonneg _) (hBound V),?_⟩
  apply tendsto_tsum_of_dominated_convergence hMass
  · intro i
    rw [← hRow (orderedField gc U) i]
    exact (bulkVacuumBBFRow_tendsto_of_coefficients g (fun V => mask (UV V))
      (mask (orderedField gc U)) (word i.1) _ hLim).congr'
      (Eventually.of_forall (fun V => hRow (UV V) i))
  · exact Eventually.of_forall hBound

end TiltedIsing.Impl.RG.Packet3

