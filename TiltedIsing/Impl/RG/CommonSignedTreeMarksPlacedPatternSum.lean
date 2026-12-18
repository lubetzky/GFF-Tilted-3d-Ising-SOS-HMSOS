-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksAllocatedPatternSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacementSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedPattern

/-! # Reindexing the positive majorant at fixed complete degrees -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal

/-- The positive placed majorant at fixed degrees is independent of
the selection of external slots and of the black and white slot counts. -/
theorem correctionPlacedPattern_tsum
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (M : (Fin r → CorrectionPattern) → ℝ≥0∞) :
    (∑' (x : Fin n → JetLeg × Pt) (z : Fin (q+q) → JetLeg × Pt)
      (m : ℕ) (e : Fin m → CoefficientRgEdge) (owner : Fin m → Fin r),
        let μ := (↑(List.ofFn fun k => (owner k, e k)) :
          Multiset (Fin r × CoefficientRgEdge)).toFinsupp
        ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
          M (fun v => ⟨(f.words v).length, Fin.append z x ∘ (f.words v).get,
            (fun i => μ.curry i) v⟩)) =
    ∑' (y : (v : Fin r) → Fin (f.words v).length → JetLeg × Pt)
      (u : Fin r → FirstBulkSourceMultiIndex),
        M (fun v => ⟨(f.words v).length, y v, u v⟩) := by
  calc
    _ = ∑' (x : Fin n → JetLeg × Pt) (z : Fin (q+q) → JetLeg × Pt)
          (u : Fin r → FirstBulkSourceMultiIndex),
            M (fun v => ⟨(f.words v).length, Fin.append z x ∘ (f.words v).get, u v⟩) :=
      tsum_congr fun x => tsum_congr fun z =>
        correctionAllocatedPattern_tsum
          (fun u => M (fun v => ⟨(f.words v).length, Fin.append z x ∘ (f.words v).get, u v⟩))
    _ = _ := correctionPlacement_tsum f (fun y => ∑' u : Fin r → FirstBulkSourceMultiIndex, M (fun v =>
      ⟨(f.words v).length, y v, u v⟩))

/-- Summing the fixed-degree majorants over the actual complete child
degrees (at least two) embeds into the full pattern tuple sum. -/
theorem correctionPlacedPattern_tsum_degree_le {r : ℕ}
    (M : (Fin r → CorrectionPattern) → ℝ≥0∞) :
    (∑' (d : Fin r → ℕ) (y : (v : Fin r) → Fin (d v + 2) → JetLeg × Pt)
      (u : Fin r → FirstBulkSourceMultiIndex),
        M (fun v => ⟨d v + 2, y v, u v⟩)) ≤ ∑' p, M p := by
  let A (d : Fin r → ℕ) :=
    ((v : Fin r) → Fin (d v + 2) → JetLeg × Pt) × (Fin r → FirstBulkSourceMultiIndex)
  let place (a : Σ d, A d) (v : Fin r) : CorrectionPattern :=
    ⟨a.1 v + 2, a.2.1 v, a.2.2 v⟩
  have hi : Function.Injective place := by
    rintro ⟨d, y, u⟩ ⟨d', y', u'⟩ h
    have hd : d = d' := funext fun v =>
      Nat.add_right_cancel (congrArg Sigma.fst (congrFun h v))
    subst d'
    congr 1
    apply Prod.ext
    · funext v
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (congrFun h v)).2)
    · funext v
      exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (congrFun h v)).2)
  calc
    _ = ∑' a : Σ d, A d, M (place a) := by
      refine (tsum_congr fun d => (ENNReal.tsum_prod'
        (f := fun b : A d => M (place ⟨d,b⟩))).symm).trans ?_
      exact (ENNReal.tsum_sigma' (M ∘ place)).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hi _

end TiltedIsing.Impl.RG.P188
