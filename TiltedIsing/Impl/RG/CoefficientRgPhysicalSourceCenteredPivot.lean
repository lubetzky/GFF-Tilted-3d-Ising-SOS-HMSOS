-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledHistoryBound
import Mathlib.Tactic

/-! # Summing the marked pivot in centered source estimates -/

public section

namespace TiltedIsing.Impl.RG

/-- The full marked endpoint mass is exactly the sum of the relative
pivot masses. If the pivot is translated to zero, the source moves to the
negative pivot location. The spatial reserve is carried unchanged
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredPivotMass_of_markedMass
    {m : ℕ} (pivot : Fin m) (κ s : ℝ)
    (K : (Fin m → JetLeg × (ℤ × ℤ)) → ℝ) :
    let mass (z : Fin m → JetLeg × (ℤ × ℤ)) :=
      jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) (fun j => (z j).2)) * K z
    let Y := {y : Fin m → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}
    let massAt (t : ℤ × ℤ) (y : Y) :=
      jetPositionWeight κ s (Fin.cons (-t) (fun j => (y.val j).2)) *
        K (fun j => ((y.val j).1, (y.val j).2 + t))
    Summable mass →
      (∀ t, Summable (massAt t)) ∧ Summable (fun t => ∑' y, massAt t y) ∧
        (∑' t, ∑' y, massAt t y) = ∑' z, mass z := by
  intro mass Y massAt h
  let e := (Equiv.prodComm (ℤ × ℤ) Y).trans
    (pinnedTranslationEquiv (L := JetLeg) (X := ℤ × ℤ) pivot)
  have he (t : ℤ × ℤ) (y : Y) : mass (e (t, y)) = massAt t y := by
    change jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) (fun j => (y.val j).2 + t)) *
      K (fun j => ((y.val j).1, (y.val j).2 + t)) = _
    have hsites : Fin.cons (0 : ℤ × ℤ) (fun j => (y.val j).2 + t) =
        fun j => (Fin.cons (-t) (fun j => (y.val j).2) : Fin (m + 1) → ℤ × ℤ) j + t := by
      funext j
      exact Fin.cases (by simp) (fun k => by simp) j
    unfold massAt
    rw [hsites, jetPositionWeight, jetPositionWeight, jetPositionDiameter_translate]
  have hprod : Summable (mass ∘ e) := e.summable_iff.mpr h
  have hsum (t : ℤ × ℤ) : (∑' y, (mass ∘ e) (t, y)) = ∑' y, massAt t y :=
    tsum_congr (he t)
  have hmass : Summable (fun t => ∑' y, massAt t y) := hprod.prod.congr hsum
  refine ⟨fun t => (hprod.prod_factor t).congr (he t), hmass, ?_⟩
  exact (tsum_congr hsum).symm.trans (hprod.tsum_prod.symm.trans (e.tsum_eq mass))

/-- Sum the nonnegative centered integrals over the pivot slices
using a single full marked endpoint mass (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGCenteredPivotSum_of_fiber
    {Y : Type*} (F : (ℤ × ℤ) × Y → ℝ) (hF : ∀ z, 0 ≤ F z)
    (N : ℤ × ℤ → ℝ) (hN : Summable N) (C : ℝ)
    (hfiber : ∀ t, Summable (fun y => F (t, y)) ∧ (∑' y, F (t, y)) ≤ C * N t) :
    Summable F ∧ (∑' z, F z) ≤ C * ∑' t, N t := by
  have hdom := hN.mul_left C
  have hsum : Summable (fun t => ∑' y, F (t, y)) :=
    .of_nonneg_of_le (fun t => tsum_nonneg fun y => hF (t, y)) (fun t => (hfiber t).2) hdom
  have hprod : Summable F := (summable_prod_of_nonneg hF).2 ⟨fun t => (hfiber t).1, hsum⟩
  rw [hprod.tsum_prod]
  exact ⟨hprod, (hsum.tsum_le_tsum (fun t => (hfiber t).2) hdom).trans_eq tsum_mul_left⟩

end TiltedIsing.Impl.RG
