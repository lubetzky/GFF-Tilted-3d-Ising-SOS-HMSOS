-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import Mathlib.Tactic

/-! # The ordinary fast row in the centered planar expansion -/

public section

namespace TiltedIsing.Impl.RG

/-- The ordinary Wick word budget controls the raw fast row before its
external permutation average, as needed for the empty allocation. -/
theorem SourceRGOrdinaryWickWordBudget.rawFastRow_summable
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {E : Finset CoefficientRgEdge} (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    {ρ s : ℝ} {ζ : ℂ} {R : NNReal} (h : SourceRGOrdinaryWickWordBudget G input ρ s ζ R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    Summable (fun z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ) =>
      jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask
        (fun _ => input 0)) (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance G.value z)) := by
  classical
  let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let f := sourceRGOutgoingWickTerm G d (fun _ => input 0) α x
  have hπ : Summable (fun u : I × Hist => ‖f (Equiv.refl _, u.1, u.2)‖) :=
    (h.1 d α x).prod_factor (Equiv.refl _)
  let b := (d.external.factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization
    (q := d.pairs) (n := d.external) d.family
  have hb : b ≠ 0 := by
    dsimp only [b, jetKernelOneStepDatumNormalization]
    have hn : (d.external.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_ne_zero (inv_ne_zero hn) (div_ne_zero hn
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  let raw (z : I) := jetKernelOneStepInputProduct d.family
    (sourceRGRawMaskedInput d.family d.mask (fun _ => input 0))
    (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant d.family (jetKernelOneStepCovariance G.value z)
  have hSum (z : I) : (∑ u : Hist, f (Equiv.refl _, z, u)) = b * raw z := by
    let A := jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask (fun _ => input 0))
      (jetKernelOneStepOccurrences z α x)
    let C := jetKernelOneStepCovariance G.value z
    have hEven (i : Fin (r + 1)) : Even (d.family.words i).length := by
      simpa only [d.length] using d.even i
    have hC := renormalizedVertexCumulant_eq_sum_sourceRGWickHistory
      (q := d.pairs) (n := d.external) d.family hEven C
    have hHist (u : Hist) : f (Equiv.refl _, z, u) = b * (A *
        (sourceRGWickHistorySign d.family u *
          sourceShellHistoryValue u.1.val d.family.blackVertex d.family.whiteVertex u.2.val C)) := by
      simp only [f, sourceRGOutgoingWickTerm, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one,
        mul_one, Equiv.coe_refl, Function.comp_id, b, A, C]
      unfold sourceRGWickHistorySign sourceShellHistoryValue renormalizedVertexBBFChannel
      ac_rfl
    simp only [hHist, ← Finset.mul_sum]
    exact congrArg (fun u : ℂ => b * (A * u)) hC.symm
  have hMajor : Summable (fun z : I => ∑ u : Hist, ‖f (Equiv.refl _, z, u)‖) := by
    simpa only [tsum_fintype] using hπ.prod
  have hNorm : Summable (fun z : I => ‖b * raw z‖) :=
    hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => by rw [← hSum]; exact norm_sum_le _ _)
  refine ((hNorm.div_const ‖b‖).congr (fun z => ?_)).of_norm
  rw [norm_mul, mul_comm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]

/-- Retain the absolute sum over canonical colours at each positive
connected order before collapsing the colour series. -/
theorem SourceRGOrdinaryWickWordBudget.rawBranchColours_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0) (R : NNReal)
    (h : SourceRGOrdinaryWickWordBudget g input ρ s ζ R)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ∀ r, Summable fun d : JetKernelOneStepColorDatum (r + 2) =>
      sourceRGRawColorContraction g (r + 2) d (fun _ => input 0) n α x := by
  classical
  let labels {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : JetLeg :=
    if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
  let sites {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : ℤ × ℤ :=
    if h : d.external = n then x (Fin.cast h i) else 0
  let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
    sourceRGOutgoingWickBasisMass g d input (labels d) (sites d) ρ s ζ R 0
  let C := ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (n / 2)‖ *
    (s ^ jetWordOrder α / (n.factorial : ℝ))
  have hC : 0 < C := by
    have hN : 0 < ‖ζ⁻¹ ^ (n / 2)‖ := norm_pos_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
    dsimp only [C]
    positivity
  let row (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) := ((r + 2).factorial : ℂ)⁻¹ *
    sourceRGRawColorContraction g (r + 2) d (fun _ => input 0) n α x
  have hMass (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) :
      ‖row r d‖ ≤ C⁻¹ * mass d := by
    by_cases hd : d.external = n
    · subst n
      let f (u : SourceRGOutgoingWickIndex d) :=
        sourceRGOutgoingWickTerm g d (fun _ => input 0) α x u
      have hf : Summable (fun u => ‖f u‖) := h.1 d α x
      have hsigned := sourceRGRawColorContraction_hasSum_of_wickRows g d (fun _ => input 0) α x hf
      have he : mass d = C * ‖((r + 2).factorial : ℂ)⁻¹‖ * (∑' u, ‖f u‖) := by
        let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
        let P := Equiv.Perm (Fin d.external)
        let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
        let e : (H × P × Z) ≃ SourceRGOutgoingWickIndex d :=
          { toFun := fun u => (u.2.1, u.2.2, u.1)
            invFun := fun u => (u.2.2, u.1, u.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have he' : (∑ h : H, ∑ π : P, ∑' z : Z, ‖f (π, z, h)‖) = ∑' u, ‖f u‖ := by
          rw [← e.tsum_eq (fun u => ‖f u‖)]
          have hm := e.summable_iff.mpr hf
          change _ = ∑' u, ((fun u => ‖f u‖) ∘ e) u
          rw [hm.tsum_prod, tsum_fintype]
          apply Finset.sum_congr rfl
          intro v _
          rw [(hm.prod_factor v).tsum_prod, tsum_fintype]
          rfl
        have hlabels : labels d = α := by
          funext i
          change (if h : d.external = d.external then α (Fin.cast h i) else _) = α i
          rw [dite_eq_left rfl]
          rfl
        have hsites : sites d = x := by
          funext i
          change (if h : d.external = d.external then x (Fin.cast h i) else _) = x i
          rw [dite_eq_left rfl]
          rfl
        change sourceRGOutgoingWickBasisMass g d input (labels d) (sites d) ρ s ζ R 0 = _
        rw [hlabels, hsites]
        unfold sourceRGOutgoingWickBasisMass
        simp only [coefficientRgSourceTaylorReadout_zero_order, Fintype.sum_unique, pow_zero, mul_one]
        change (_ * (∑ h : H, ∑ π : P, ∑' z : Z, ‖f (π, z, h)‖)) = _
        rw [he']
        dsimp only [C]
        ring
      dsimp only [row]
      rw [he, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← hsigned.tsum_eq]
      exact norm_tsum_le_tsum_norm hf
    · have hz' : sourceRGRawColorContraction g (r + 2) d (fun _ => input 0) n α x = 0 := by
        unfold sourceRGRawColorContraction sourceRGRawSector
        exact dite_eq_right (Ne.symm hd)
      have hz : row r d = 0 := by
        dsimp only [row]
        rw [hz', mul_zero]
      rw [hz, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hC.le) (by unfold mass sourceRGOutgoingWickBasisMass; positivity)
  have hAll : Summable (fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => ‖row u.1 u.2‖) :=
    ((h.2 n α x).2.mul_left C⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hMass u.1 u.2)
  have horders := (summable_sigma_of_nonneg (fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
    norm_nonneg (row u.1 u.2))).mp hAll
  intro r
  have hr := (horders.1 r).of_norm
  have hc : (((r + 2).factorial : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (summable_mul_left_iff hc).mp hr

end TiltedIsing.Impl.RG
