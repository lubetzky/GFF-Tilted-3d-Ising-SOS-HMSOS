-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedSpatial

/-! # The area gain on the actual sourced quotient history -/

public section

namespace TiltedIsing.Impl.RG

open Classical
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual weighted parent rows on a quotient Wick history integrate each
bulk child with the integrated cost and each sourced nonroot child with the
point cost times the scale area. -/
theorem sourcedJetBBF_historyMass_le_of_mixedProfiles
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s lam P : ℝ) (hs : 0 < s) (hlam : 0 ≤ lam) (hP : 0 ≤ P)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (hpoint : ∀ l m, ‖g l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ P)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset {i : Fin (r + 1) // i ≠ root}) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0}
    ∀ (A : (i : Fin (r + 1)) → Y i → Q[Γ] → ℝ)
      (bulk : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
    (∀ i y t, 0 ≤ A i y t) →
    (∀ i : {i : Fin (r + 1) // i ≠ root}, i ∉ pins → ∀ y t, A i.val y t ≤ bulk i.val y) →
    (∀ i : {i : Fin (r + 1) // i ≠ root}, i ∉ pins → (∑ y, bulk i.val y) ≤ N i.val) →
    (∀ i : pins, (∑ y, ∑ t, A i.val.val y t) ≤ N i.val.val) →
    (∑ y, ∑ t, A root y t) ≤ N root →
    letI : DecidablePred (fun x : Fin (r + 1) → Q[Γ] => x root = 0) :=
      fun _ => Classical.propDecidable _
    let Z := {x : Fin (r + 1) → Q[Γ] // x root = 0}
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e => e.val.2) h.1.val
    let row := jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot h
    (∑ y : (i : Fin (r + 1)) → Y i, ∑ t : Q[Γ], ∑ x : Z,
      (∏ i, A i (y i) (x.val i + t)) *
        ∏ i, row y i (x.val i.val - x.val
          (renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root i))) ≤
      (∏ i, N i) * ((s ^ 2 * P) ^ pins.card * lam ^ (r - pins.card)) := by
  intro Y A bulk N hA hdom hBulk hPinned hRoot Z G row
  have hRow (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
      (i : {i : Fin (r + 1) // i ≠ root}) :=
    jetBBFParentRow_summable a g ht (finiteVolumeJetBBFLineWeight Γ κ s) s (lam / s ^ 2)
      (fun _ _ => Summable.of_finite) hline root pivot h y i
  have hInt y i : (∑' t, row y i t) ≤ lam := (hRow y i).2.trans_eq (by field_simp [hs.ne'])
  have hPoint y i t : row y i t ≤ s ^ 2 * P := by
    let z := jetBBFParentEndpoints a h root pivot y i t
    exact mul_le_mul_of_nonneg_left (hpoint z.1 z.2) (sq_nonneg s)
  have hNonneg y i t : 0 ≤ row y i t := by
    simp only [row, jetBBFParentRow, finiteVolumeJetBBFLineWeight]
    positivity
  have hb := sourcedGraphSpatialSum_of_mixedProfiles G
    (wickSpanningTrees_isTree h.1.property).connected root pins A hA bulk N
    hdom hBulk hPinned hRoot row (fun _ => s ^ 2 * P) (fun _ => lam)
    (fun _ => mul_nonneg (sq_nonneg s) hP) (fun _ => hlam) hNonneg
    (fun y i _ => hPoint y i) (fun y i _ => hInt y i)
  have hCard : Fintype.card {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins} = r - pins.card := by
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_coe]
    congr 1
    exact (Fintype.card_subtype_compl (fun i : Fin (r + 1) => i = root)).trans (by simp)
  simpa only [Finset.prod_const, Finset.card_univ, hCard] using hb

end TiltedIsing.Impl.RG
