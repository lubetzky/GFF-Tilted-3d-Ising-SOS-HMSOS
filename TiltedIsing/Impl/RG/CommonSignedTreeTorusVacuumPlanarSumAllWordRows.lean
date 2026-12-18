-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordEnvelope

/-! # Absolute mass on the original all-word planar carriers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private def allWord_vacuumRowsEquiv (T : RGTorusShape) (m : ℕ) :
    (Σ r : ℕ, Σ _ : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
      (Fin m → rgPeriodLattice T.basis) × BulkVacuumDegreeRows (r := r) degree) ≃
    (Fin m → rgPeriodLattice T.basis) × BulkVacuumRowIndex (m+1) where
  toFun := fun ⟨r, owner, _, γ, d, h⟩ => ⟨γ, r, d.val, owner, h⟩
  invFun := fun ⟨γ, r, d, owner, h⟩ => ⟨r, owner, d.degree, γ, ⟨d, rfl⟩, h⟩
  left_inv := by rintro ⟨r, owner, _, γ, ⟨d, rfl⟩, h⟩; rfl
  right_inv := by rintro ⟨γ, r, d, owner, h⟩; rfl

private theorem allWord_reindexVacuumMass_of_inputDom
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {A L : ℝ}
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) :
    let Γ := Fin m → rgPeriodLattice T.basis
    ∀ (weight : Γ → ℝ), (∀ γ, 0 ≤ weight γ) →
    let V := Σ r : ℕ, Σ _ : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
      Γ × BulkVacuumDegreeRows (r := r) degree
    let b (u : V) := weight u.2.2.2.1 * allWord_vacuumImageRow g B T w u.1 u.2.1 u.2.2.1 u.2.2.2
    let row (u : Γ × BulkVacuumRowIndex (m+1)) :=
      let e := List.ofFn (vacuumLiftedSourceEdge T w u.1)
      let owner (j : Fin e.length) := u.2.2.2.1 (Fin.cast List.length_ofFn j)
      bulkVacuumBBFRow g U e ⟨u.2.1, u.2.2.1, owner, u.2.2.2.2⟩
    Summable b → (∑' u, b u) ≤ A * L^(m+1) →
      Summable (fun u => weight u.1 * ‖row u‖) ∧
      (∑' u, weight u.1 * ‖row u‖) ≤ A * L^(m+1) := by
  intro Γ weight hw V b row hbs hb
  let E : V ≃ _ := allWord_vacuumRowsEquiv T m
  let v (u : V) := weight u.2.2.2.1 * allWord_vacuumImageRow g U T w u.1 u.2.1 u.2.2.1 u.2.2.2
  have hEq (u : V) : v u = weight (E u).1 * ‖row (E u)‖ := by
    rcases u with ⟨r, owner, degree, γ, d, h⟩
    exact congrArg (weight γ * ·)
      (allWord_vacuumImageRow_eq_norm g U T w r owner degree ⟨γ,⟨d,h⟩⟩)
  have hLe (u : V) : v u ≤ b u :=
    mul_le_mul_of_nonneg_left
      (allWord_vacuumImageRow_le_of_inputDom g U B hDom T w u.1 u.2.1 u.2.2.1 u.2.2.2)
      (hw _)
  have hv : Summable v := hbs.of_nonneg_of_le
    (fun u => (hEq u).symm ▸ mul_nonneg (hw _) (norm_nonneg _)) hLe
  refine ⟨E.summable_iff.mp (hv.congr hEq),?_⟩
  calc
    _ = ∑' u, v u := (E.tsum_eq (fun u => weight u.1 * ‖row u‖)).symm.trans
      (tsum_congr fun u => (hEq u).symm)
    _ ≤ ∑' u, b u := Summable.tsum_le_tsum hLe hv hbs
    _ ≤ _ := hb

/-- The vacuum majorant bounds the original signed rows on the complete
image and BBF carrier. The cast from the ordered word to its list
representation preserves each labelled allocation. -/
theorem allWord_signedVacuum_mass_le_of_planarEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {s A L : ℝ}
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) :
    let row (u : (Fin m → rgPeriodLattice T.basis) × BulkVacuumRowIndex (m+1)) :=
      let e := List.ofFn (vacuumLiftedSourceEdge T w u.1)
      let owner (j : Fin e.length) := u.2.2.2.1 (Fin.cast List.length_ofFn j)
      bulkVacuumBBFRow g U e ⟨u.2.1, u.2.2.1, owner, u.2.2.2.2⟩
    Summable (fun u => ‖row u‖) ∧ (∑' u, ‖row u‖) ≤ A * L^(m+1) := by
  have hb := (hMass T w).1
  simpa only [one_mul] using allWord_reindexVacuumMass_of_inputDom (A := A) (L := L)
    hDom T w (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [one_mul] using hb.1) (by simpa only [one_mul] using hb.2)

/-- The same reindexing preserves spatial weights on the relative images. -/
theorem allWord_signedVacuum_weightedMass_le_of_planarEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {κ s A L : ℝ}
    (hMass : AllWordWeightedVacuumAt g B κ s A L)
    (hDom : ∀ e n a z, ‖U e n a z‖ ≤ ‖B e n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (weight : (Fin m → rgPeriodLattice T.basis) → ℝ) (hw₀ : ∀ γ, 0 ≤ weight γ)
    (hw : ∀ γ (v : Pt), weight γ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range fun j =>
        rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ j).1+v))))) :
    let row (u : (Fin m → rgPeriodLattice T.basis) × BulkVacuumRowIndex (m+1)) :=
      let e := List.ofFn (vacuumLiftedSourceEdge T w u.1)
      let owner (j : Fin e.length) := u.2.2.2.1 (Fin.cast List.length_ofFn j)
      bulkVacuumBBFRow g U e ⟨u.2.1, u.2.2.1, owner, u.2.2.2.2⟩
    Summable (fun u => weight u.1 * ‖row u‖) ∧
      (∑' u, weight u.1 * ‖row u‖) ≤ A * L^(m+1) := by
  have hb := hMass T w weight hw₀ hw
  exact allWord_reindexVacuumMass_of_inputDom hDom T w weight hw₀ hb.1 hb.2

/-- The emitted majorant dominates the actual ordered rows on the same
image, root, position and jet carrier. -/
theorem allWord_signedField_mass_le_of_planarEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U B : SourceWord → Raw} {s A L : ℝ} (hs : 0 ≤ s)
    (hMass : AllWordPlanarEnvelopeAt g B s A L)
    (hDom : ∀ w n a z i, ‖orderedFieldRoot g U w i n a z‖ ≤
      vacuumPlanarCorrectionRootEnvelope g B w n a z i)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (k : ℕ) (hk : k = 0 ∨ k = 2) :
    let I := ((Fin m → rgPeriodLattice T.basis) × OrderedFieldRoot) ×
      (Fin (k+2) → JetLeg × Pt)
    let row (u : I) := s ^ jetWordOrder (Prod.fst ∘ u.2) *
      ‖orderedFieldRoot g U (List.ofFn (vacuumLiftedSourceEdge T w u.1.1)) u.1.2
        (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2)‖
    Summable row ∧ (∑' u, row u) ≤ A * L^(m+1) * (Real.sqrt s)⁻¹^(k+2) := by
  intro I row
  let b (u : I) := s ^ jetWordOrder (Prod.fst ∘ u.2) *
    vacuumPlanarCorrectionRootEnvelope g B (List.ofFn (vacuumLiftedSourceEdge T w u.1.1))
      (k+2) (Prod.fst ∘ u.2) (Prod.snd ∘ u.2) u.1.2
  have hb : Summable b ∧ (∑' u, b u) ≤ A * L^(m+1) * (Real.sqrt s)⁻¹^(k+2) :=
    (hMass T w).2 k hk
  have hLe (u : I) : row u ≤ b u := mul_le_mul_of_nonneg_left (hDom _ _ _ _ _) (pow_nonneg hs _)
  have hra (u : I) : 0 ≤ row u := mul_nonneg (pow_nonneg hs _) (norm_nonneg _)
  have hr := hb.1.of_nonneg_of_le hra hLe
  exact ⟨hr, (Summable.tsum_le_tsum hLe hr hb.1).trans hb.2⟩

end TiltedIsing.Impl.RG.Packet3

