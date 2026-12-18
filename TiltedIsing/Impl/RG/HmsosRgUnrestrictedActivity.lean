-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UnrestrictedTorusMarkedActivity
public import TiltedIsing.Impl.RG.HmsosRgAdmissible

/-! # Unrestricted rooted activity for the HMSOS envelopes

This specializes the all-partial-matching activity estimate to the actual
canonical torus envelopes in `hmsosRgAdmissible`. The finite carrier remains
the whole `RGTorusPattern T`, including patterns with no reference-tile
extension.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

local instance hmsosUnrestrictedActivityPatternEq (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _

/-- The unrestricted rooted activity estimate with the canonical HMSOS
thin and fat envelopes. The effective fat entropy includes the fixed
`shapeConstant / scale` correction from the source rooted-count field.
-/
theorem hmsosRgUnrestrictedRootActivity_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (ζ : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hεζ : 4 * ((hmsosRgAdmissible K hK).epsilon β +
      (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) ≤ ζ)
    (hthinHalf : (hmsosRgAdmissible K hK).C₀ *
      Real.exp (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 2) ≤ 1 / 2)
    (hthinA : (hmsosRgAdmissible K hK).C₀ *
      Real.exp (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 2) ≤
        Real.exp (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 3)) :
    unrestrictedTorusRootActivity root
        ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) ζ ≤
      2 * Real.exp (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 3) +
        4 * ζ⁻¹ * Real.exp (-ζ * (hmsosRgAdmissible K hK).fatSize β / 2) := by
  classical
  let D := hmsosRgAdmissible K hK
  let A := D.c₀ * Real.rpow β (2 / 5)
  let ε := D.epsilon β + D.shapeConstant / (T.scale : ℝ)
  let ct := D.torusThinEnvelope β () T hT
  let cf := D.torusFatEnvelope β () T hT
  have hξ : () ∈ D.parameterRange := by
    simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hct (P : RGTorusPattern T) :
      ct P ≤ Real.exp (-A * (rgTorusPatternSize P : ℝ)) := by
    simpa [ct, A] using D.torus_thin_envelope β hβ () hξ T hT P
  have hcf (P : RGTorusPattern T) :
      cf P ≤ Real.exp (ε * (rgTorusPatternSize P : ℝ)) := by
    apply (D.torus_fat_envelope β hβ () hξ T hT P).trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp [ε]
    exact le_add_of_nonneg_right (div_nonneg D.shapeConstant_pos.le
      (Nat.cast_nonneg _))
  have hfatSize (P : RGTorusPattern T) (hn : cf P ≠ 0) :
      D.fatSize β ≤ (rgTorusPatternSize P : ℝ) := by
    exact D.torus_fat_size β hβ () hξ T hT P
      (D.torus_fat_envelope_support β hβ () hξ T hT P hn)
  have hthinCount (m : ℕ) :
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
        root ∈ rgTorusPatternSupport P ∧ ct P ≠ 0 ∧
          rgTorusPatternSize P = m)).card : ℝ) ≤ D.C₀ ^ m := by
    let S := (Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
      root ∈ rgTorusPatternSupport P ∧ ct P ≠ 0 ∧ rgTorusPatternSize P = m)
    let V := rgTorusRootedPatterns T root m
      (fun P => D.torusThin β () T hT P)
    have hsubset : (S : Set (RGTorusPattern T)) ⊆ V := by
      intro P hP
      obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hP
      obtain ⟨hroot, _, hsize⟩ := hcond
      change rgTorusPatternSize P = m ∧ D.torusThin β () T hT P ∧
        root ∈ rgTorusPatternSupport P
      refine ⟨hsize, ?_, hroot⟩
      change True
      trivial
    have hcard : S.card ≤ V.ncard := by
      have := Set.ncard_le_ncard hsubset (Set.toFinite V)
      rw [Set.ncard_coe_finset] at this
      exact this
    have hV := D.torus_thin_root_count β hβ () hξ T hT root m
    have hcardR : (S.card : ℝ) ≤ (V.ncard : ℝ) := by exact_mod_cast hcard
    exact hcardR.trans hV
  have hfatCount (m : ℕ) :
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
        root ∈ rgTorusPatternSupport P ∧ cf P ≠ 0 ∧
          rgTorusPatternSize P = m)).card : ℝ) ≤ Real.exp (ε * m) := by
    let S := (Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
      root ∈ rgTorusPatternSupport P ∧ cf P ≠ 0 ∧ rgTorusPatternSize P = m)
    let V := rgTorusRootedPatterns T root m (fun P => D.torusFat β () T hT P)
    have hsubset : (S : Set (RGTorusPattern T)) ⊆ V := by
      intro P hP
      obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hP
      obtain ⟨hroot, hnonzero, hsize⟩ := hcond
      change rgTorusPatternSize P = m ∧ D.torusFat β () T hT P ∧
        root ∈ rgTorusPatternSupport P
      refine ⟨hsize, ?_, hroot⟩
      exact D.torus_fat_envelope_support β hβ () hξ T hT P hnonzero
    have hcard : S.card ≤ V.ncard := by
      have := Set.ncard_le_ncard hsubset (Set.toFinite V)
      rw [Set.ncard_coe_finset] at this
      exact this
    have hV := D.torus_fat_root_count β hβ () hξ T hT root m
    have hcast : (S.card : ℝ) ≤ (V.ncard : ℝ) := by exact_mod_cast hcard
    calc
      (S.card : ℝ) ≤ (V.ncard : ℝ) := hcast
      _ ≤ Real.exp ((D.epsilon β + D.shapeConstant / (T.scale : ℝ)) * m) := hV
      _ = Real.exp (ε * m) := by rfl
  change unrestrictedTorusRootActivity root ct cf A ζ ≤ _
  have hB : 0 ≤ D.fatSize β := by
    exact (mul_nonneg D.c₀_pos.le (Real.sqrt_nonneg β)).trans (D.fatSize_lower β hβ)
  have hε : 0 ≤ ε := by
    dsimp [ε]
    exact add_nonneg (D.epsilon_pos β hβ).le
      (div_nonneg D.shapeConstant_pos.le (by positivity))
  exact unrestrictedTorusRootActivity_le_of_envelopeBounds root ct cf A
    (D.fatSize β) D.C₀ ε ζ D.C₀_pos.le hB hε hζ hζ1 hεζ (by simpa [A] using hthinHalf)
    (by simpa [A] using hthinA) hct hcf hfatSize hthinCount hfatCount

end
end TiltedIsing.Impl.RG
end
