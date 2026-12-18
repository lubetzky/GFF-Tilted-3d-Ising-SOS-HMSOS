-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialOutput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import Mathlib.Tactic

/-! # The spatial endpoint on the complete shell Fourier grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The black coordinate vector in the shell colour decomposition. -/
theorem witnessEndpoint_shellGridBlackCoords {m : ℕ} (i : Fin m) :
    torusFirstStepGeneratorColorEquiv m (blackVector i) = (Pi.single i 1, 0) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff]
  · simp [torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff,
      show m + j.val ≠ i.val by omega]

/-- The white coordinate vector in the shell colour decomposition. -/
theorem witnessEndpoint_shellGridWhiteCoords {m : ℕ} (i : Fin m) :
    torusFirstStepGeneratorColorEquiv m (whiteVector i) = (0, Pi.single i 1) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff,
      show j.val ≠ m + i.val by omega]
  · simp [torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff]

/-- At an arbitrary mode of either flavour grid, the spatial
one-occurrence coefficient and the shifted-grid coefficient coincide
after inverse-character reindexing and restoration of the two colour
normalizations (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellGrid_siteFields_eq_spatialOutput
    {T : RGTorusShape} {d m : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin (2*d)) (i : Fin m) :
    let Γ := torusFirstStepModePeriodLattice T
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let mode := torusFirstStepCharacterModeIndex T (grid i).2⁻¹
    let u := torusFirstStepGeneratorColorEquiv n
      (witnessSpatialOutputToEmbedding y rB rW (Function.Embedding.refl (Fin n)) out
        (Pi.single j (1 : ℂ)))
    let v := torusFirstStepGeneratorColorEquiv m (∑ ω : Fin 2,
      let α := if (out j).2 then jetWhiteLabel ω else jetBlackLabel ω
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero x)
    (u.1 mode, u.2 mode) =
      (((n : ℂ)⁻¹ * (rB : ℂ)⁻¹) * v.2 i,
        (Fintype.card Q[Γ] : ℂ) * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹) * v.1 i) := by
  intro Γ n τ x mode u v
  let χ := (grid i).2
  let η := ((torusFirstStepCharacterModeIndex T).symm mode)
  have hη : η = χ⁻¹ := (torusFirstStepCharacterModeIndex T).symm_apply_apply _
  let q (k : Fin (2*d)) := torusFirstStepModeQuotientEquiv T (out k).1
  have hs (f : Fin (2*d) → ℂ) :
      (∑ k : Fin (2*d), (Pi.single j (1 : ℂ) : Fin (2*d) → ℂ) k * f k) = f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hu : (u.1 mode, u.2 mode) =
      (((n : ℂ)⁻¹ * (rB : ℂ)⁻¹) * (if (out j).2 then χ⁻¹ x else 0),
        (torusFirstStepModeGauge y * (rW : ℂ)⁻¹) * (if (out j).2 then 0 else χ x)) := by
    simp only [u, witnessSpatialOutputToEmbedding, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    change (((n : ℂ)⁻¹ * (rB : ℂ)⁻¹) *
        ∑ k : Fin (2*d), (if (out k).2 then (Pi.single j 1 : Fin (2*d) → ℂ) k * η (q k) else 0),
      (torusFirstStepModeGauge y * (rW : ℂ)⁻¹) *
        ∑ k : Fin (2*d), (if (out k).2 then 0 else (Pi.single j 1 : Fin (2*d) → ℂ) k * η (-q k))) = _
    have h₁ := hs (fun k => if (out k).2 then η (q k) else 0)
    have h₂ := hs (fun k => if (out k).2 then 0 else η (-q k))
    simp only [mul_ite, mul_zero] at h₁ h₂
    rw [h₁, h₂, hη]
    simp [q, x]
  let ω₀ := (grid i).1
  have hsum (f : Fin 2 → AddChar Q[Γ] ℂ → ℂ) :
      (∑ ω : Fin 2, ∑ γ : AddChar Q[Γ] ℂ,
        f ω γ * (Pi.single (grid.symm (ω,γ)) 1 : Fin m → ℂ) i) = f ω₀ χ := by
    calc
      _ = ∑ w : FiniteVolumeBBFGrid Γ,
          f w.1 w.2 * (Pi.single (grid.symm w) 1 : Fin m → ℂ) i := (Fintype.sum_prod_type _).symm
      _ = ∑ k : Fin m, f (grid k).1 (grid k).2 * (Pi.single k 1 : Fin m → ℂ) i := by
        simpa only [grid.symm_apply_apply] using (grid.sum_comp
          (fun w => f w.1 w.2 * (Pi.single (grid.symm w) 1 : Fin m → ℂ) i)).symm
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · simp [ω₀, χ]
        · intro k _ hk
          simp [Pi.single_eq_of_ne hk.symm]
        · simp
  have hb (ω : Fin 2) : (jetBlackLabel ω).val % 2 = 0 := by fin_cases ω <;> decide
  have hw (ω : Fin 2) : ¬ (jetWhiteLabel ω).val % 2 = 0 := by fin_cases ω <;> decide
  have hbf (ω : Fin 2) : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> rfl
  have hwf (ω : Fin 2) : infraredLabelFlavor (jetWhiteLabel ω) = ω := by fin_cases ω <;> rfl
  have hvol : (Fintype.card Q[Γ] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Q[Γ]))
  rw [hu]
  by_cases h : (out j).2 = true
  · have hv : (v.1 i, v.2 i) = (0, χ⁻¹ x) := by
      simp only [v, h, ite_true, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
        jetLegMultiplier_zero, one_mul, hw, ite_false, hwf, finiteVolumeBBFCharge,
        map_sum, map_smul, witnessEndpoint_shellGridWhiteCoords, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, Finset.sum_apply,
        Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      exact congrArg (fun z : ℂ => ((0 : ℂ), z)) (hsum (fun _ γ => γ⁻¹ x))
    rw [show v.1 i = 0 from congrArg Prod.fst hv, show v.2 i = χ⁻¹ x from congrArg Prod.snd hv]
    simp [h]
  · have hf := Bool.eq_false_of_not_eq_true h
    have hv : (v.1 i, v.2 i) = ((Fintype.card Q[Γ] : ℂ)⁻¹ * χ x, 0) := by
      simp only [v, hf, Bool.false_eq_true, ite_false, finiteVolumeBBFSiteField,
        finiteVolumeBBFGridField, jetLegMultiplier_zero, one_mul, hb, ite_true, hbf,
        finiteVolumeBBFCharge, map_sum, map_smul, witnessEndpoint_shellGridBlackCoords, Prod.fst_sum,
        Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      have hsum' :
          (∑ ω : Fin 2, ∑ γ : AddChar Q[Γ] ℂ,
            γ x * ((Fintype.card Q[Γ] : ℂ)⁻¹ * (Pi.single (grid.symm (ω,γ)) 1 : Fin m → ℂ) i)) =
              (Fintype.card Q[Γ] : ℂ)⁻¹ * χ x := by
        rw [← hsum (fun _ γ => γ x), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        exact mul_left_comm _ _ _
      exact congrArg (fun z : ℂ => (z, (0 : ℂ))) hsum'
    rw [show v.1 i = _ from congrArg Prod.fst hv, show v.2 i = 0 from congrArg Prod.snd hv]
    simp only [hf, Bool.false_eq_true, ite_false, mul_zero, Prod.mk.injEq, true_and]
    field_simp

end TiltedIsing.Impl.Transfer
