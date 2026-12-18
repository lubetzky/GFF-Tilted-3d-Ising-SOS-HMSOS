-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFieldTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksUVTaylor

/-! # Reconstruction of the two outputs from absolute roots -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}

private theorem correctedSource_empty_fields
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) (R : ℝ≥0)
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a c R < ⊤)
    (l : SourceWord) (α : Fin 0 → JetLeg) (p : Fin 0 → Pt) :
    T.correctedSource l 0 α p = 0 := by
  have hi (l' : SourceWord) : input T l' 0 α p = 0 := by
    by_contra h
    have hf := (input_placement_of_ne_zero T a c R hR hW l' 0 (fun i => (α i, p i)) h).1
    omega
  have hx {r : ℕ} (b : JetKernelOneStepColorDatum r) (U : Fin r → Raw) :
      sourceRGRawColorContraction (pairing T) r b U 0 α p = 0 := by
    have hn := b.nonconstant
    change 2 ≤ b.external at hn
    have hd : 0 ≠ b.external := by omega
    simp only [sourceRGRawColorContraction, sourceRGRawSector]
    split
    · rename_i h
      exact (hd h).elim
    · rfl
  change orderedField (pairing T) (input T) l 0 α p = 0
  simp [orderedField, hi, hx, allocate]

/-- Finish the signed reconstruction after bounding the joint coefficient
mass and the two absolute root families. The field-free degree of the
ordered field is zero, while the separate based scalar is retained. -/
theorem corrected_of_mass_and_root_summability
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c K a₀ c₀ : Pos) (r R : ℝ≥0)
    (hR : 0 < R) (hr : r ≤ R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    (hM : ∀ ρ : ℝ≥0, ρ ≤ r → mass T a c ρ ≤ ENNReal.ofReal (K.val * (d + ρ)))
    (hField : ∀ l n α p, 0 < n →
      Summable (fun i => ‖orderedFieldRoot (pairing T) (input T) l i n α p‖))
    (hUV : ∀ l : SourceWord, l ≠ [] →
      Summable (fun i => ‖connectedScalarRoot (pairing T) (input T) l i‖)) :
    Corrected T a c K r := by
  have hm := (hM r le_rfl).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hM, ?_, ?_, ?_, uv_taylor_of_finite_mass T a c a₀ c₀ r R hR hr hW hm⟩
  · intro l n α p hn
    have hs := hField l n α p hn
    refine ⟨hs, ?_⟩
    change HasSum _ (orderedField (pairing T) (input T) l n α p)
    rw [orderedField_eq_tsum_roots_of_summable _ _ _ _ _ _ hs]
    exact hs.of_norm.hasSum
  · exact fun l hl => ⟨hUV l hl, connectedScalarRoot_hasSum_of_summable _ _ l (hUV l hl)⟩
  · intro n α p
    cases n with
    | zero =>
      have hz (l : SourceWord) := correctedSource_empty_fields T a₀ c₀ R hR hW l α p
      refine ⟨fun _ _ _ => by simp [hz], ?_⟩
      intro E A _
      simp only [hz, zero_mul]
      have hv : T.sourceField A 0 α p = 0 := by
        simp [sourceField_reduction, coefficientRgSourceTaylorSum, hz]
      rw [hv]
      exact ⟨by simp, hasSum_zero⟩
    | succ n =>
      exact correctedSource_taylor_of_finite_mass T a c a₀ c₀ r R hR hW hm (Nat.succ_pos n) α p

end TiltedIsing.Impl.RG.P188
