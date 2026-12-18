-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedDomination
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Degree weights and the ordinary sector of the prepared input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

theorem physicalT2_sectorRow_nonneg
    (K : SourceWord → Raw) {m : ℕ} (typ : Fin m → Fin 3) {κ ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : 0 < s) (z : Σ k, CorrectionPositiveWord k m) :
    0 ≤ correctionSectorRow K typ κ ρ s z := by
  unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
  positivity

/-- The source-free relative sector is exactly the same engineering
norm as for the ordinary kernel. -/
theorem physicalT2_ordinarySector_of_normAt {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ : ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) :
    let f := correctionSectorRow (fun _ => K.value) (fun i : Fin 0 => i.elim0) κ ρ s
    Summable f ∧ (∑' z, f z) = (K.normAt κ ρ s).toReal := by
  intro f
  let I := Σ k, (Fin (k+2) → JetLeg) × RGAnchoredPositionTuple (k+1)
  let e : (Σ k, CorrectionPositiveWord k 0) ≃ I :=
    { toFun := fun z => ⟨z.1, Prod.fst ∘ z.2.1.val, ⟨Prod.snd ∘ z.2.1.val,z.2.1.property⟩⟩
      invFun := fun z => ⟨z.1,⟨fun i => (z.2.1 i,z.2.2.val i),z.2.2.property⟩,fun i => i.elim0⟩
      left_inv := by
        intro z
        apply Sigma.ext (by rfl)
        apply heq_of_eq
        apply Prod.ext (Subtype.ext (by rfl))
        exact funext fun i => i.elim0
      right_inv := fun _ => rfl }
  let row (z : I) :=
    (ρ^(z.1+2) * s^(((z.1+2 : ℕ) : ℝ)/2-2)) *
      (s^jetWordOrder z.2.1 * jetPositionWeight κ s z.2.2.val / ((z.1+2).factorial : ℝ)) *
        ‖K.value (z.1+2) z.2.1 z.2.2.val‖
  have hrow (z : I) : 0 ≤ row z := by unfold row jetPositionWeight; positivity
  have he (z) : f z = row (e z) := by
    unfold f correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight row
      jetPositionWeight
    have hEmpty : Set.range (rgIntegerDisplacement ∘ z.2.2) = ∅ := by
      ext x
      simp
    rw [hEmpty,Set.union_empty,jetKernelOneStep_diameter_eq_range]
    dsimp only [e,Equiv.coe_fn_mk,Function.comp_def]
    ring
  have heq : K.normAt κ ρ s = ∑' z : I, ENNReal.ofReal (row z) := by
    unfold JetKernel.normAt
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro k
    rw [ENNReal.tsum_prod']
    unfold JetKernel.degreeNorm
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    rw [K.sectorNorm_eq_at κ s (k+1) a 0, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [add_zero,row,Nat.cast_add,Nat.cast_ofNat]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity : 
      0 < ((k+2).factorial : ℝ)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hS : Summable row := by
    have H : (∑' z : I, ‖row z‖ₑ) ≠ ⊤ := by
      simpa only [← ofReal_norm, Real.norm_of_nonneg (hrow _), ← heq] using hK.ne
    exact (tsum_enorm_ne_top_iff_summable_norm.mp H).congr
      (fun z => Real.norm_of_nonneg (hrow z))
  refine ⟨(e.summable_iff.mpr hS).congr (fun z => (he z).symm),?_⟩
  rw [tsum_congr he,e.tsum_eq row,heq, ← ENNReal.ofReal_tsum_of_nonneg hrow hS,
    ENNReal.toReal_ofReal (tsum_nonneg hrow)]

/-- On the second shell, one division of the incoming fields spends
at most half the degree radius. Halving the scale costs at most four
in the engineering factor and only decreases the spatial weight. -/
theorem physicalT2_sector_normalize_halfScale
    (K : SourceWord → Raw) {m : ℕ} (typ : Fin m → Fin 3)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (ζ : ℂ) (hζ : 1/2 ≤ ‖ζ‖)
    (h : Summable (correctionSectorRow K typ κ ρ s)) :
    let f := correctionSectorRow (fun w => sourceRGRawNormalize ζ (K w))
      typ κ (ρ/2) (s/2)
    Summable f ∧ (∑' z, f z) ≤ 4 * ∑' z, correctionSectorRow K typ κ ρ s z := by
  intro f
  have hζ' : ‖ζ‖⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < ‖ζ‖)).mpr
    linarith
  have hle (z : Σ k, CorrectionPositiveWord k m) :
      f z ≤ 4 * correctionSectorRow K typ κ ρ s z := by
    let n := z.1+2
    let a := Prod.fst ∘ z.2.1.val
    let x := Prod.snd ∘ z.2.1.val
    let e := List.ofFn fun j => (selectedPatchFourierCoord (z.2.2 j),typ j)
    let D := Metric.diam (Set.range (rgIntegerDisplacement ∘ x) ∪
      Set.range (rgIntegerDisplacement ∘ z.2.2))
    have hsqrt : Real.sqrt (s/2) ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith)
    have hweight : (ρ/2 * Real.sqrt (s/2))^n * ‖ζ‖⁻¹^(n/2) ≤ (ρ * Real.sqrt s)^n := by
      calc
        _ ≤ (ρ/2 * Real.sqrt s)^n * (2 : ℝ)^n := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _) _ (by positivity)
            (by positivity)
          exact (pow_le_pow_left₀ (by positivity) hζ' _).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
        _ = _ := by rw [← mul_pow]; congr 1; ring
    have hW :
        (s/2)^jetWordOrder a * Real.exp (κ*Real.sqrt (s/2*D)) ≤
          s^jetWordOrder a * Real.exp (κ*Real.sqrt (s*D)) := by
      have hD : 0 ≤ D := Metric.diam_nonneg
      gcongr <;> linarith
    have hscale (v u : ℝ) (hu : 0 < u) :
        v^n * u ^ ((n : ℝ)/2-2) = (v * Real.sqrt u)^n / u^2 := by
      rw [← initialOutgoingEngineering_eq _ hu, mul_pow]
      ring
    change (ρ/2)^n * (s/2)^((n:ℝ)/2-2) *
        ((s/2)^jetWordOrder a * Real.exp (κ*Real.sqrt (s/2*D)) / (n.factorial : ℝ) *
          ‖ζ⁻¹^(n/2) * K e n a x‖) ≤
      4 * (ρ^n * s^((n:ℝ)/2-2) *
        (s^jetWordOrder a * Real.exp (κ*Real.sqrt (s*D)) / (n.factorial : ℝ) *
          ‖K e n a x‖))
    rw [hscale _ _ (by positivity),hscale _ _ hs,norm_mul,norm_pow,norm_inv]
    calc
      _ = 4 * (((ρ/2 * Real.sqrt (s/2))^n * ‖ζ‖⁻¹^(n/2)) / s^2 *
        ((s/2)^jetWordOrder a * Real.exp (κ*Real.sqrt (s/2*D)) / (n.factorial : ℝ) *
          ‖K e n a x‖)) := by ring
      _ ≤ _ := by gcongr
  have hS := (h.mul_left 4).of_nonneg_of_le
    (physicalT2_sectorRow_nonneg _ typ (by positivity) (by positivity)) hle
  exact ⟨hS,(hS.tsum_le_tsum hle (h.mul_left 4)).trans_eq (tsum_mul_left ..)⟩

end TiltedIsing.Impl.RG.Packet3
