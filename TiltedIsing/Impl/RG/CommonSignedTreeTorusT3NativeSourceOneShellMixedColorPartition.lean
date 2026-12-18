-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarColorCount
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration

/-! # Planar colour masses for mixed children

Source-free children carry pinned bulk mass. Positive-source children carry
absolute joint mass with every source location retained in the diameter.
-/

public section

open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Real planar mass of one selected input colour word in BBF units. -/
@[expose] noncomputable def sourcedMixedPlanarColorMass {p : Fin 2 → ℝ × ℝ} {m : ℕ}
    (e : Fin m → ℤ × ℤ) (V : JetKernel p) (F : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (n : ℕ) (b : Fin (n + 2) → Bool) : ℝ :=
  if m = 0 then
    ((s ^ 2)⁻¹ * ‖((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ)‖) *
      (V.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)).toReal
  else
    (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e F κ ρ s b a x)).toReal

theorem sourcedMixedPlanarColorMass_nonneg {p : Fin 2 → ℝ × ℝ} {m : ℕ}
    (e : Fin m → ℤ × ℤ) (V : JetKernel p) (F : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (n : ℕ) (b : Fin (n + 2) → Bool) :
    0 ≤ sourcedMixedPlanarColorMass e V F κ ρ s n b := by
  unfold sourcedMixedPlanarColorMass
  split_ifs <;> positivity

/-- Summing the mixed colour mass reconstructs the planar degree mass,
using absolute summability to convert the colour sums to real values. -/
theorem sourcedMixedPlanarColorMass_sum_of_norm {p : Fin 2 → ℝ × ℝ} {m : ℕ}
    (e : Fin m → ℤ × ℤ) (V : JetKernel p) (F : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (hV : V.FiniteAt κ ρ s) (hF : m ≠ 0 → planarSourcedJetRowNorm e F 2 κ ρ s < ⊤) :
    ∑ b, sourcedMixedPlanarColorMass e V F κ ρ s n b =
      if m = 0 then
        ((s ^ 2)⁻¹ * ‖((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ)‖) *
          (V.degreeNorm κ s n).toReal
      else
        (∑' a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
          ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial) *
            (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) *
              ‖F n a x‖)).toReal := by
  by_cases hm : m = 0
  · simp only [sourcedMixedPlanarColorMass, ite_eq_left hm, ← Finset.mul_sum]
    rw [hV.sum_wordColorMask_toReal hρ hs]
  · simpa only [sourcedMixedPlanarColorMass, ite_eq_right hm] using
      planarSourcedJetColorMass_sum_of_norm e F κ ρ s (hF hm) n

/-- Valid balanced colour assignments form a subpartition of the
complete product of the single-child colour masses. -/
theorem sourcedMixedPlanarColorMass_product_le {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (d k : Fin r → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) k)
    (m : Fin r → ℕ) (e : (i : Fin r) → Fin (m i) → ℤ × ℤ)
    (V : Fin r → JetKernel p) (F : Fin r → PlanarSourcedJetRows) (κ ρ s : ℝ) :
    let M (i : Fin r) := sourcedMixedPlanarColorMass (e i) (V i) (F i) κ ρ s (d i)
    (∑ b : JetKernelOneStepColorFiber d k S, ∏ i, M i (b.val i)) ≤
      ∏ i, ∑ b, M i b := by
  intro M
  let P (b : (i : Fin r) → Fin (d i + 2) → Bool) := ∏ i, M i (b i)
  calc
    _ ≤ ∑ b, P b := by
      change (∑ b : JetKernelOneStepColorFiber d k S, P b.val) ≤ ∑ b, P b
      exact Finset.sum_le_sum_of_injOn Subtype.val
        (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => le_rfl) (fun b _ _ =>
          Finset.prod_nonneg (fun i _ => sourcedMixedPlanarColorMass_nonneg _ _ _ _ _ _ _ (b i)))
    _ = _ := (Fintype.prod_sum M).symm

/-- The occurrence factorial in a selected anchor profile is exactly the
factorial of its child's complete degree. -/
theorem JetKernelOneStepColorDatum.mixedPlanarColorMass_mul_factorial
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin r)
    {m : ℕ} (e : Fin m → ℤ × ℤ) (V : Fin r → JetKernel p) (F : PlanarSourcedJetRows)
    (κ ρ s : ℝ) :
    (if m = 0 then (d.family.words i).length.factorial *
      d.inputMass V κ s (fun j => ((ρ ^ (d.degree j + 2) * (Real.sqrt s) ^ (d.degree j + 2) : ℝ) : ℂ)) i
    else (d.degree i + 2).factorial *
      (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e F κ ρ s (d.color i) a x)).toReal) =
      (d.family.words i).length.factorial * sourcedMixedPlanarColorMass e (V i) F κ ρ s
        (d.degree i) (d.color i) := by
  by_cases hm : m = 0
  · simp only [sourcedMixedPlanarColorMass, ite_eq_left hm]
    unfold JetKernelOneStepColorDatum.inputMass
    congr 4
    funext α
    exact propext (d.mask_original i α)
  · simp only [sourcedMixedPlanarColorMass, ite_eq_right hm, d.length i]

end TiltedIsing.Impl.RG
