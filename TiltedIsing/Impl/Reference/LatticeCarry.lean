-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
import TiltedIsing.Impl.Reference.LabelledPretrimCarry
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Irrelevant carry on signed lattice coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem ofReal_three_fifths : ENNReal.ofReal (3/5 : ℝ) = 3/5 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5)]
  norm_num

/-- Field division on an irrelevant lattice family, with the next engineering
radius and the incoming spatial radius. The position addresses are unchanged. -/
noncomputable def nativeJetLatticeCarry {I : Type*} {m : ℕ}
    (f : I → ℕ) (T κ ρ r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (site : ℤ × ℤ → ℝ × ℝ) (hf : ∀ l, Even (f l))
    (hirr : ∀ l, 3 ≤ f l / 2 + (ordinaryJetOrder (dirs l) + m))
    (hρ : 0 ≤ ρ) (hr : 0 < r) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 17/16) :
    nativeJetLatticeFamilies m f T κ ρ r r dirs site →+
      nativeJetLatticeFamilies m f T κ ρ (r/2) r dirs site where
  toFun U := ⟨⟨fun l => ζ^(f l / 2) • U.val.val l, by
    change nativeJetFamilyMassAt f T κ ρ (r/2) r dirs _ < ⊤
    by_cases h : 0 < r*T
    · letI : Fact (0 < r*T) := ⟨h⟩
      have hU : nativeJetFamilyMassAt f T κ ρ r r dirs U.val.val < ⊤ := U.val.property
      simp only [nativeJetFamilyMassAt, dite_eq_left h] at hU ⊢
      refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ofReal_three_fifths ▸ ENNReal.ofReal_lt_top) hU)
      unfold nativeJetFamilyMass
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun l =>
        nativeLabelled_pretrimCarry_le (hf l) (dirs l) (hirr l) T κ ρ r hρ hr ζ hζ
          (U.val.val l)
    · simp [nativeJetFamilyMassAt, h]⟩, by
    intro l E hE hdisj
    change (ζ^(f l / 2) • U.val.val l) E = 0
    rw [smul_apply, U.property l E hE hdisj, smul_zero]⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    exact smul_zero _
  map_add' U V := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    exact smul_add _ _ _

/-- The lattice carry has norm at most `3/5` in either source sector.
Its signed difference obeys the same bound by additivity. -/
theorem nativeJetLatticeCarry_norm_le {I : Type*} {m : ℕ}
    (f : I → ℕ) (T κ ρ r : ℝ) [Fact (0 < r*T)]
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (hf : ∀ l, Even (f l)) (hirr : ∀ l, 3 ≤ f l / 2 + (ordinaryJetOrder (dirs l) + m))
    (hρ : 0 ≤ ρ) (hr : 0 < r) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 17/16)
    (U : nativeJetLatticeFamilies m f T κ ρ r r dirs site) :
    nativeJetLatticeRealNorm m f T κ ρ (r/2) r dirs site
      (nativeJetLatticeCarry f T κ ρ r dirs site hf hirr hρ hr ζ hζ U) ≤
    (3/5) * nativeJetLatticeRealNorm m f T κ ρ r r dirs site U := by
  unfold nativeJetLatticeRealNorm
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp
  rw [ENNReal.ofReal_mul (by norm_num),
    ofReal_nativeJetFamilyRealNorm m f T κ ρ (r/2) r dirs _,
    ENNReal.ofReal_toReal (show nativeJetFamilyMassAt f T κ ρ r r dirs U.val.val ≠ ⊤
      from U.val.property.ne), ofReal_three_fifths]
  simp only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < r*T)]
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun l =>
    nativeLabelled_pretrimCarry_le (hf l) (dirs l) (hirr l) T κ ρ r hρ hr ζ hζ (U.val.val l)

/-- Halving the spatial radius is nonexpansive at fixed engineering
radius. The same signed lattice addresses are used in both norms. -/
noncomputable def nativeJetLattice_halfSpatial {I : Type*} {m : ℕ}
    (f : I → ℕ) (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (site : ℤ × ℤ → ℝ × ℝ) (hT : 0 < T) (hr : 0 < r) (hκ : 0 ≤ κ)
    (hslots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m)) :
    nativeJetLatticeFamilies m f T κ ρ s r dirs site →+
      nativeJetLatticeFamilies m f T κ ρ s (r/2) dirs site where
  toFun U := ⟨⟨U.val.val, by
    letI : Fact (0 < r*T) := ⟨mul_pos hr hT⟩
    letI : Fact (0 < (r/2)*T) := ⟨mul_pos (half_pos hr) hT⟩
    have hU : nativeJetFamilyMassAt f T κ ρ s r dirs U.val.val < ⊤ := U.val.property
    change nativeJetFamilyMassAt f T κ ρ s (r/2) dirs U.val.val < ⊤
    simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hr hT),
      dite_eq_left (mul_pos (half_pos hr) hT)] at hU ⊢
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => ?_) hU
    letI := hslots l
    apply mul_le_mul' le_rfl
    apply lintegral_mono
    exact referencePlanar_scaledTorusSteinerWeight_mono T (r/2) r κ hT
      (half_pos hr) hr (by linarith) hκ⟩, U.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The half-spatial-radius map retains the full pretrim carry gain. -/
theorem nativeJetLattice_halfSpatial_norm_le {I : Type*} {m : ℕ}
    (f : I → ℕ) (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (site : ℤ × ℤ → ℝ × ℝ) (hT : 0 < T) (hr : 0 < r) (hκ : 0 ≤ κ)
    (hslots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    (U : nativeJetLatticeFamilies m f T κ ρ s r dirs site) :
    nativeJetLatticeRealNorm m f T κ ρ s (r/2) dirs site
      (nativeJetLattice_halfSpatial f T κ ρ s r dirs site hT hr hκ hslots U) ≤
      nativeJetLatticeRealNorm m f T κ ρ s r dirs site U := by
  letI : Fact (0 < r*T) := ⟨mul_pos hr hT⟩
  letI : Fact (0 < (r/2)*T) := ⟨mul_pos (half_pos hr) hT⟩
  unfold nativeJetLatticeRealNorm
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ofReal_nativeJetFamilyRealNorm m f T κ ρ s (r/2) dirs _,
    ENNReal.ofReal_toReal (show nativeJetFamilyMassAt f T κ ρ s r dirs U.val.val ≠ ⊤
      from U.val.property.ne)]
  simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hr hT)]
  refine ENNReal.tsum_le_tsum fun l => ?_
  letI := hslots l
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  exact referencePlanar_scaledTorusSteinerWeight_mono T (r/2) r κ hT
    (half_pos hr) hr (by linarith) hκ

end TiltedIsing.Impl.Reference.Packet7R1
