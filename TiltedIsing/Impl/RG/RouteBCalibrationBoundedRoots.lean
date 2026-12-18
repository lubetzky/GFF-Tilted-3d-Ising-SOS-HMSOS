-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationRelativeRoots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedSeries

/-! # Relative field-root mass from the sectors used by an ordered word -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- At a fixed positive source order the outgoing root sum uses only the
incoming sectors through that order. The ordinary strict margin pays the
connected-order series, and the finitely many sourced sectors determine
the source weight in that series. -/
theorem packet9RouteB_orderedRelativeRoots_of_boundedSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1 / 8) (hsmall : 2 * (Ci / Cg) * x < 1)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U)
    {m : ℕ}
    (hSector : ∀ {l : ℕ}, l ≤ m + 1 → ∀ (col : Fin l → Fin 3),
      Summable (correctionSectorRow U col κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    (c : Fin (m + 1) → Fin 3) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin (n + 2) → Pt)) =>
      ‖orderedFieldRoot g U (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i)))
        q.2.1 (n + 2) a q.2.2‖) := by
  classical
  obtain ⟨t, A, ht, _, _, hA, hAs, hAx, hInput⟩ :=
    physicalT2_inputReserve_of_sectorMass (m + 1) U κ hρ G.scale_pos hSector hOrd
  let V (w : SourceWord) : Raw := if w.length ≤ m + 1 then U w else 0
  have hAgree (w : SourceWord) (hw : w.length ≤ m + 1) : V w = U w := if_pos hw
  have hCovV : PhysicalT2SourceCovariant p V := by
    intro v w n a z
    by_cases hw : w.length ≤ m + 1
    · simpa only [V, List.length_map, if_pos hw] using hCov v w n a z
    · simp only [SourceRGRawTranslates, V, List.length_map, if_neg hw, Pi.zero_apply, zero_mul]
  have hSectorV {l : ℕ} (col : Fin l → Fin 3) :
      Summable (correctionSectorRow V col κ ρ s) := by
    by_cases hl : l ≤ m + 1
    · exact (hSector hl col).congr (fun z => by
        simp only [correctionSectorRow, correctionRelativeSourceMass, V, List.length_ofFn, if_pos hl])
    · exact summable_zero.congr (fun z => by
        simp only [correctionSectorRow, correctionRelativeSourceMass, V, List.length_ofFn,
          if_neg hl, Pi.zero_apply, norm_zero, mul_zero])
  have hInputV {l : ℕ} (col : Fin l → Fin 3) (k : ℕ) :
      let child := correctionRelativeSourceMass V (0 : Fin (k + 2)) col κ s
      Summable child ∧
        ((ρ * Real.sqrt s) ^ (k + 2) / s ^ 2) * (∑' z, child z) ≤ t⁻¹ ^ l * A k := by
    intro child
    by_cases hl : l ≤ m + 1
    · have he : child = correctionRelativeSourceMass U (0 : Fin (k + 2)) col κ s := by
        funext z
        simp only [child, correctionRelativeSourceMass, V, List.length_ofFn, if_pos hl]
      rw [he]
      exact hInput hl col k
    · have he : child = 0 := by
        funext z
        simp [child, correctionRelativeSourceMass, V, hl]
      rw [he]
      exact ⟨summable_zero, by simp only [Pi.zero_apply, tsum_zero, mul_zero]; positivity [hA k]⟩
  apply (packet9RouteB_orderedRelativeRoots_of_inputReserve G hκ hCi hCg hρ hτ ht hsmall
    A hA hAs hAx V hCovV hSectorV hInputV c n a).congr
  rintro ⟨v, i, z⟩
  let w : SourceWord := List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 v i, c i))
  have hw : w.length ≤ m + 1 := List.length_ofFn.le
  change ‖orderedFieldRoot g V w i (n + 2) a z‖ = ‖orderedFieldRoot g U w i (n + 2) a z‖
  rcases i with _ | (d | ⟨l,d⟩)
  · simp only [orderedFieldRoot, hAgree w hw]
  · simp only [orderedFieldRoot, hAgree w hw]
  · have hAlloc (R : (Fin (l + 2) → Raw) → ℂ) : allocate w V R = allocate w U R := by
      unfold allocate
      apply congrArg (fun u : ℂ => (w.length.factorial : ℂ)⁻¹ * u)
      apply Finset.sum_congr rfl
      intro owner _
      have hChildren (j : Fin (l + 2)) :
          V (subword w owner j) = U (subword w owner j) := by
        apply hAgree
        unfold subword
        exact (List.length_filterMap_le _ _).trans (List.length_ofFn.trans_le hw)
      rw [show (fun j => V (subword w owner j)) = _ from funext hChildren]
    simp only [orderedFieldRoot, hAlloc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
