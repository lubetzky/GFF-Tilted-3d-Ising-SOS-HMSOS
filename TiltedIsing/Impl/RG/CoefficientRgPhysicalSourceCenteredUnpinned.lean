-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredReindex
import Mathlib.Tactic

/-! # Unpinned spatial sum of the signed centered source datum -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The signed centered datum is summable over all occurrence positions
with its source at zero. The marked child has a spatial moment reserve
and is summed without pinning. The other children need their ordinary
pinned masses. The statement uses the pairing and child coefficients in
rescaled jet coordinates (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredDatum_sourceAnchored_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ j, Even (a.words j).length)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (k : Fin n → ℂ)
    {B R L : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    (K : (j : Fin (r + 1)) → (Fin (a.words j).length → JetLeg) →
      (Fin (a.words j).length → ℤ × ℤ) → ℂ)
    (hK : ∀ j, j ≠ root → ∀ α x t, ‖K j α (fun f => x f + t)‖ = ‖K j α x‖)
    (N : Fin (r + 1) → ℝ) :
    let g' := sourceRGRescaledPairing g s
    let Y j := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) // (y (pivot j)).2 = 0}
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    (∀ j, j ≠ root →
      let mass (y : Y j) :=
        (s ^ 2)⁻¹ * ‖K j (fun f => (y.val f).1) (fun f => (y.val f).2)‖ *
          jetPositionWeight κ s (fun f => (y.val f).2)
      Summable mass ∧ (∑' y, mass y) ≤ N j) →
    (let mass (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
      jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (z f).2)) *
        ((s ^ 2)⁻¹ * ‖K root (fun f => (z f).1) (fun f => (z f).2)‖)
     Summable mass ∧ (∑' y, mass y) ≤ N root) →
    let F (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 (fun f => (z (sourceRetainedBlock q n f)).2) *
        ‖sourceRGCenteredVertexCumulant g' a z ((a.words root).get i) ((a.words root).get l) 0 k‖ *
        ‖jetKernelOneStepInputProduct a K z‖
    Summable F ∧ (∑' z, F z) ≤ renormalizedExternalExtractionCost n *
      ((Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
          (∏ j, N j) * (max C c₁ * s) ^ r))) := by
  classical
  intro g' Y hrow hOrd hMark F
  let X := ℤ × ℤ
  let Z := ((j : Fin (r + 1)) → Y j) × {x : Fin (r + 1) → X // x root = 0}
  let e₀ := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := X) a root pivot
  let Pinned := {z : Fin (q + q + n) → JetLeg × X //
    (z ((a.words root).get (pivot root))).2 = 0}
  let e₁ : X × Pinned ≃ (Fin (q + q + n) → JetLeg × X) :=
    (Equiv.prodComm X Pinned).trans
      (pinnedTranslationEquiv (L := JetLeg) (X := X) ((a.words root).get (pivot root)))
  let e : X × Z ≃ (Fin (q + q + n) → JetLeg × X) :=
    ((Equiv.refl X).prodCongr e₀.symm).trans e₁
  let Kt (t : X) (j : Fin (r + 1)) (y : Y j) :=
    (s ^ 2)⁻¹ * ‖K j (fun f => (y.val f).1)
      (fun f => (y.val f).2 + if j = root then t else 0)‖
  let M (t : X) (y : Y root) :=
    jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
      (Fin.cons (-t) (fun f => (y.val f).2)) * Kt t root y
  let mass (t : X) := ∑' y, M t y
  have hKt (t : X) (j : Fin (r + 1)) (y : Y j) : 0 ≤ Kt t j y :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (norm_nonneg _)
  have hM := sourceRGCenteredPivotMass_of_markedMass (pivot root)
    (κ + b * Real.sqrt (Real.sqrt 2)) s
    (fun z => (s ^ 2)⁻¹ * ‖K root (fun f => (z f).1) (fun f => (z f).2)‖) hMark.1
  have hMt : ∀ t, Summable (M t) := by
    intro t
    simpa only [M, Kt, ite_true] using hM.1 t
  have hmassS : Summable mass := by
    simpa only [mass, M, Kt, ite_true] using hM.2.1
  have hmass : (∑' t, mass t) ≤ N root := by
    apply le_trans _ hMark.2
    exact le_of_eq (by simpa only [mass, M, Kt, ite_true] using hM.2.2)
  let Nt (t : X) (j : Fin (r + 1)) := if j = root then mass t else N j
  let Count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v}))
  let A := renormalizedExternalExtractionCost n *
    (Count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ j ∈ Finset.univ.erase root, N j) * (max C c₁ * s) ^ r)))
  have hN (j : Fin (r + 1)) (hj : j ≠ root) : 0 ≤ N j := by
    refine (tsum_nonneg fun y => ?_).trans (hOrd j hj).2
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (norm_nonneg _)) (Real.exp_nonneg _)
  have hA : 0 ≤ A := by
    unfold A Count renormalizedExternalExtractionCost
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (by positivity))
            (Finset.prod_nonneg fun j hj => hN j (Finset.ne_of_mem_erase hj)))
          (pow_nonneg (mul_nonneg (hC.trans (le_max_left _ _)) S.scale_pos.le) _))))
  have hfiber (t : X) : Summable (fun z : Z => F (e (t, z))) ∧
      (∑' z : Z, F (e (t, z))) ≤ A * mass t := by
    have hord' (j : Fin (r + 1)) (hj : j ≠ root) :
        let m (y : Y j) := Kt t j y * jetPositionWeight κ s (fun f => (y.val f).2)
        Summable m ∧ (∑' y, m y) ≤ Nt t j := by
      simpa only [Kt, Nt, ite_eq_right hj, add_zero] using hOrd j hj
    obtain ⟨hs, hsum⟩ := sourceRGCenteredDatum_spatialSum_of_markedMoment S hC hb
      a heven root pivot i l (-t) k hB hR hL hk hBL hRL hD hrow (Kt t) (Nt t)
      (hKt t) hord'
      (by
        apply (hMt t).congr
        intro y
        exact mul_comm _ _)
      (by
        simp only [Nt, ite_true, mass, M]
        exact le_of_eq (tsum_congr fun _ => mul_comm _ _))
    let Q (yx : Z) :=
      let z := (e₀.symm yx).val
      jetPositionWeight κ s (Fin.cons (-t) (fun f => (z (sourceRetainedBlock q n f)).2)) *
        ((s ^ 2) ^ r * ‖sourceRGCenteredVertexCumulant g' a z
          ((a.words root).get i) ((a.words root).get l) (-t) k‖) *
        ∏ j, Kt t j (yx.1 j)
    change Summable Q at hs
    change (∑' z, Q z) ≤ _ at hsum
    have heq (yx : Z) : F (e (t, yx)) = Q yx := by
      let z := (e₀.symm yx).val
      change F (configTranslate z t) = _
      exact sourceRGCenteredDatum_reindexPivot g' a root pivot i l k κ s S.scale_pos K hK t
        yx.1 yx.2
    have hprod : (∏ j, Nt t j) = mass t * ∏ j ∈ Finset.univ.erase root, N j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
      simp only [Nt, ite_true]
      congr 1
      exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    simp_rw [heq]
    refine ⟨hs, hsum.trans_eq ?_⟩
    rw [hprod]
    unfold A Count
    ring
  have hnonneg (z : Fin (q + q + n) → JetLeg × X) : 0 ≤ F z := by
    unfold F sourceAnchoredAreaWeight
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨hS, hsum⟩ := sourceRGCenteredPivotSum_of_fiber (F ∘ e)
    (fun z => hnonneg (e z)) mass hmassS A hfiber
  refine ⟨e.summable_iff.mp hS, ?_⟩
  rw [← e.tsum_eq F]
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_left hmass hA).trans_eq
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  unfold A Count
  ring

end TiltedIsing.Impl.RG
