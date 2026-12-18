-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExteriorProjection
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredPairingFromFull
import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickTests
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedAlternatingSummable
import Mathlib.Tactic

/-! # Exterior projection preserves the adapted low tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

private theorem sourceRG_test_row_summable {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (α : Fin n → JetLeg) (K : (Fin n → ℤ × ℤ) → ℂ)
    (hK : Summable K) :
    Summable (fun x => K x * ∏ l, φ.jetValue l (α l) (x l)) := by
  let C (l : Fin n) := ∫ q, ‖((φ l (α l).1).jet (α l).2).density q‖
    ∂((φ l (α l).1).jet (α l).2).spectralMeasure
  have hm (x : Fin n → ℤ × ℤ) : ‖∏ l, φ.jetValue l (α l) (x l)‖ ≤ ∏ l, C l := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun l _ => ((φ l (α l).1).jet (α l).2).norm_value_le _)
  apply Summable.of_norm
  refine (hK.norm.mul_right (∏ l, C l)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _)

private theorem sourceRG_zeroSpectral_jet (R : ℝ) (a : JetLeg) (z : ℂ) :
    ((JetLowFunction.zeroSpectral R a.1).jet a.2).value z = 0 := by
  rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum _ _).1]
  exact integral_zero_measure _

private theorem sourceRGExteriorProject_eq_of_exterior
    (U : SourceRGRawKernel) (hU : SourceRGRawExteriorField U)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :
    sourceRGRawExteriorProject U (2 * k + 2) α x = U (2 * k + 2) α x := by
  classical
  by_cases ha : (∑ l, jetKernelOneStepColorCharge (α l)) = 0
  · simp only [sourceRGRawExteriorProject, show (∃ l, 2 * k + 2 = 2 * l + 2) from ⟨k, rfl⟩,
      ha, and_self, ite_true, jetKernelOneStepAlternating, hU.1]
    have hs (π : Equiv.Perm (Fin (2 * k + 2))) :
        (π.sign : ℂ) * ((π.sign : ℂ) * U (2 * k + 2) α x) = U (2 * k + 2) α x := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    have hne : ((2 * k + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k + 2)
    field_simp [hne]
  · simp only [sourceRGRawExteriorProject, ha, and_false, ite_false, hU.2 _ α x ha]

/-- If the physical field has the exterior sign and zero charge, its
outgoing low tests are unchanged by projecting a representative onto
the balanced exterior field. Select the finite colors first and then
move each signed occurrence permutation to the test family. -/
theorem hmsosSampledSourceCenteredPairingAt_exteriorProject
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U W : SourceRGRawKernel)
    (hU : SourceRGRawExteriorField U)
    (hu : ∀ k α, Summable (U (2 * k + 2) α))
    (hp : HmsosSampledSourceCenteredPairingAt D j U W)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) :
    HmsosSampledSourceCenteredPairingAt D j U (sourceRGRawExteriorProject W) := by
  classical
  let R := sourceRGRawRestoreMarkedRepresentative 0 U W
  obtain ⟨hvR, _, hfull⟩ := hmsosSampledSourceCenteredPairingAt_restoreFull D j U W hκ hρ v hv hu hp
  obtain ⟨P, -, hP⟩ := sourceRGRawExteriorProjection_exists
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hWp := hP κ ρ s W v hv
  have hRp := hP κ ρ s R v hvR
  have hrows (K : SourceRGRawKernel)
      (hK : ∀ i, P v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        K (2 * i.1 + 2) i.2.1 i.2.2) (k : ℕ) α :
      Summable (K (2 * k + 2) α) :=
    (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hs K (P v) hK k α).of_norm
  have hProj : HmsosSampledSourceCenteredPairingAt D j U (sourceRGRawExteriorProject R) := by
    apply hmsosSampledSourceCenteredPairingAt_of_fullLowPairing D j U _ hu (hrows _ hRp)
    intro k T φ hT hφ
    let n := 2 * k + 2
    let L := Fin n → JetLeg
    let X := Fin n → ℤ × ℤ
    let charge (α : L) := ∑ l, jetKernelOneStepColorCharge (α l)
    let bal (K : SourceRGRawKernel) (α : L) (x : X) := if charge α = 0 then K n α x else 0
    have hsplit (K : SourceRGRawKernel) (α : L) (x : X) :
        sourceRGRawExteriorProject K n α x = jetKernelOneStepAlternating (bal K) α x := by
      have hq (π : Equiv.Perm (Fin n)) : charge (α ∘ π) = charge α := Equiv.sum_comp π (fun l => jetKernelOneStepColorCharge (α l))
      simp only [sourceRGRawExteriorProject, show (∃ l, n = 2 * l + 2) from ⟨k, rfl⟩, true_and]
      change (if charge α = 0 then jetKernelOneStepAlternating (K n) α x else 0) =
        jetKernelOneStepAlternating (bal K) α x
      by_cases ha : charge α = 0
      · simp only [ite_eq_left ha, jetKernelOneStepAlternating, bal, hq]
      · simp only [ite_eq_right ha, jetKernelOneStepAlternating, bal, hq, mul_zero, Finset.sum_const_zero]
    have hRrow α : Summable (R n α) :=
      (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hs R v hvR k α).of_norm
    have hrow (θ : JetLowFamily T n) (K : SourceRGRawKernel) (hK : ∀ α, Summable (K n α)) (α : L) :
        Summable (fun x => bal K α x * ∏ l, θ.jetValue l (α l) (x l)) := by
      by_cases ha : charge α = 0
      · simpa only [bal, ite_eq_left ha] using sourceRG_test_row_summable θ α _ (hK α)
      · simp only [bal, ite_eq_right ha, zero_mul, summable_zero]
    have hcolor (θ : JetLowFamily T n)
        (hθ : ∀ i b, ∀ᵐ q ∂(θ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
        (c : Fin n → Fin 4) :
        (∑ α : L, ∑' x : X, (U n α x * ∏ l, θ.jetValue l (α l) (x l)) *
          (if (fun l => (α l).1) = c then (1 : ℂ) else 0)) =
        (∑ α : L, ∑' x : X, (R n α x * ∏ l, θ.jetValue l (α l) (x l)) *
          (if (fun l => (α l).1) = c then (1 : ℂ) else 0)) := by
      let ψ : JetLowFamily T n := fun l b => if b = c l then θ l b else JetLowFunction.zeroSpectral T b
      have hψ l b : ∀ᵐ q ∂(ψ l b).spectralMeasure, q ∈ jetAdaptedLowRegion D j := by
        by_cases h : b = c l
        · simpa only [ψ, ite_eq_left h] using hθ l b
        · simp [ψ, h, JetLowFunction.zeroSpectral]
      have htest (α : L) (x : X) :
          (∏ l, ψ.jetValue l (α l) (x l)) =
            (∏ l, θ.jetValue l (α l) (x l)) *
              (if (fun l => (α l).1) = c then (1 : ℂ) else 0) := by
        by_cases hc : (fun l => (α l).1) = c
        · simp only [ite_eq_left hc, mul_one]
          exact Finset.prod_congr rfl fun l _ => by simp only [JetLowFamily.jetValue, ψ,
            ite_eq_left (congrFun hc l)]
        · have hoff : ∃ l, (α l).1 ≠ c l := by simpa only [funext_iff, not_forall] using hc
          obtain ⟨l, hl⟩ := hoff
          rw [ite_eq_right hc, mul_zero]
          apply Finset.prod_eq_zero (Finset.mem_univ l)
          simpa only [JetLowFamily.jetValue, ψ, ite_eq_right hl] using sourceRG_zeroSpectral_jet T (α l) {re := (x l).1, im := (x l).2}
      have he := hfull n (by dsimp [n]; omega) ⟨k + 1, by dsimp [n]; omega⟩ ψ hT hψ
      simpa only [htest, mul_assoc] using he
    have hbal (θ : JetLowFamily T n)
        (hθ : ∀ i b, ∀ᵐ q ∂(θ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) :
        (∑ α : L, ∑' x : X, bal U α x * ∏ l, θ.jetValue l (α l) (x l)) =
        (∑ α : L, ∑' x : X, bal R α x * ∏ l, θ.jetValue l (α l) (x l)) := by
      let C := Finset.univ.filter (fun c : Fin n → Fin 4 =>
        ∑ l, jetKernelOneStepColorCharge (c l, JetMultiIndex.zero) = 0)
      have he (K : SourceRGRawKernel) (α : L) :
          (∑' x : X, bal K α x * ∏ l, θ.jetValue l (α l) (x l)) =
          ∑ c ∈ C, ∑' x : X, K n α x * (∏ l, θ.jetValue l (α l) (x l)) *
            (if (fun l => (α l).1) = c then (1 : ℂ) else 0) := by
        let c₀ := fun l => (α l).1
        have hn : c₀ ∈ C ↔ charge α = 0 := by
          constructor
          · intro h
            exact (Finset.mem_filter.mp (show c₀ ∈ C from h)).2
          · intro h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, h⟩
        have hzero (c : Fin n → Fin 4) (_hc : c ∈ C) (h : c ≠ c₀) :
            (∑' x : X, K n α x * (∏ l, θ.jetValue l (α l) (x l)) *
              (if c₀ = c then (1 : ℂ) else 0)) = 0 := by simp [Ne.symm h]
        by_cases ha : charge α = 0
        · rw [Finset.sum_eq_single_of_mem c₀ (hn.mpr ha) hzero]
          simp [bal, ha, c₀]
        · have hnot : c₀ ∉ C := fun h => ha (hn.mp h)
          rw [Finset.sum_eq_zero (fun c hc => hzero c hc (fun h => hnot (h ▸ hc)))]
          simp only [bal, ha, ite_false, zero_mul, tsum_zero]
      simp_rw [he]
      rw [Finset.sum_comm (s := Finset.univ) (t := C),
        Finset.sum_comm (s := Finset.univ) (t := C)]
      exact Finset.sum_congr rfl (fun c _ => hcolor θ hθ c)
    have hUproj (α : L) (x : X) : sourceRGRawExteriorProject U n α x = U n α x :=
      sourceRGExteriorProject_eq_of_exterior U hU k α x
    calc
      _ = ∑ α : L, ∑' x : X, jetKernelOneStepAlternating (bal U) α x *
          ∏ l, φ.jetValue l (α l) (x l) := by
        simp only [← hsplit, hUproj]
        rfl
      _ = ∑ α : L, ∑' x : X, jetKernelOneStepAlternating (bal R) α x *
          ∏ l, φ.jetValue l (α l) (x l) := by
        have h₁ := jetWickAlternatedForm_eq_ordered_tests (n := 2 * k) (bal U) φ
          (fun π α => hrow (fun l => φ (π l)) U (hu k) α)
        have h₂ := jetWickAlternatedForm_eq_ordered_tests (n := 2 * k) (bal R) φ
          (fun π α => hrow (fun l => φ (π l)) R hRrow α)
        rw [h₁, h₂]
        congr 1
        apply Finset.sum_congr rfl
        intro π _
        congr 1
        exact hbal (fun l => φ (π l)) (fun l a => hφ (π l) a)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro α _
        apply tsum_congr
        intro x
        rw [show sourceRGRawExteriorProject R (2 * k + 2) α x =
          jetKernelOneStepAlternating (bal R) α x from hsplit R α x]
  intro k T φ hT hφ
  obtain ⟨h₁, e₁⟩ := hProj k φ hT hφ
  obtain ⟨h₂, e₂⟩ := sourceRGRawOutgoingLowTest_pairing_of_weightedCoordinates hκ hρ hs
    (sourceRGRawExteriorProject R) (sourceRGRawExteriorProject W) (P v) hRp hWp k φ
  exact ⟨fun α => ⟨(h₁ α).1, (h₂ α).2⟩, e₁.trans e₂⟩

end TiltedIsing.Impl.RG
