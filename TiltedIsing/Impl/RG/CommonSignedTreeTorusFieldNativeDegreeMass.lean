-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeProfileMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeRetainedCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeInputReserve
import Mathlib.Tactic

/-! # The fixed emitted degree sum at each complete degree vector -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The native datum records the retained degree profile, original
retained subset and compatible colour choice before assigning any
positions. Only the profiles of the requested emitted degree enter. -/
abbrev EmittedNativeDegreeProfile {r : ℕ} (degree : Fin (r+1) → ℕ) (n : ℕ) :=
  Σ ret : {ret // ret ∈ (jetKernelOneStepRetainedBox degree).filter (fun e => ∑ i, e i = n)},
    Σ S : JetKernelOneStepSelections (fun i => degree i + 2) ret.val,
      JetKernelOneStepColorFiber degree ret.val S

/-- Read the original colour datum in a fixed emitted sector. -/
@[expose] noncomputable def emittedNativeDegreeDatum {r n : ℕ} {degree : Fin (r+1) → ℕ}
    (v : EmittedNativeDegreeProfile degree n) : JetKernelOneStepColorDatum (r+1) :=
  jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree v.1.val v.2.1 v.2.2

private theorem sum_weighted_fintype_sigma {I : Type*} [Fintype I] {J : I → Type*}
    (R : (i : I) → J i → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h₀ : ∀ i z, 0 ≤ R i z) (h : ∀ i, Summable (R i)) :
    let row (z : Σ i, J i) := a * R z.1 z.2
    Summable row ∧ (∑' z, row z) = a * ∑ i, ∑' z, R i z := by
  intro row
  have hm : Summable row := (summable_sigma_of_nonneg (fun z => mul_nonneg ha (h₀ z.1 z.2))).mpr
    ⟨fun i => (h i).mul_left a, Summable.of_finite⟩
  refine ⟨hm, ?_⟩
  rw [hm.tsum_sigma, tsum_fintype]
  simp only [row, tsum_mul_left, Finset.mul_sum]

private theorem emittedNative_sum_profileCount {r n : ℕ} (degree : Fin (r+1) → ℕ)
    (M : EmittedNativeDegreeProfile degree n → ℝ)
    {τ lam gain : ℝ} (hτ : 0 ≤ τ) (hτ₈ : τ ≤ 1/8) (hlam : 0 ≤ lam) (hg : 0 ≤ gain)
    (hM : ∀ (ret : {ret // ret ∈ (jetKernelOneStepRetainedBox degree).filter (fun e => ∑ i, e i = n)})
      (S : JetKernelOneStepSelections (fun i => degree i + 2) ret.val),
      (∑ b, M ⟨ret,S,b⟩) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i+2-ret.val i)) : ℝ) *
          (gain * lam^r * ∏ i, τ^(degree i+2-ret.val i))) :
    ((r+1).factorial : ℝ)⁻¹ * (∑ v, M v) ≤ gain * (2 : ℝ)^n * lam^r := by
  let f (i : Fin (r+1)) := degree i+2
  let V := (jetKernelOneStepRetainedBox degree).filter (fun e => ∑ i, e i = n)
  let counted (e : Fin (r+1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i-e i)) : ℝ) *
      ∏ i, ((f i).choose (e i) : ℝ) * τ^(f i-e i)
  rw [Fintype.sum_sigma]
  have hBound (e : V) :
      (∑ v : Σ S : JetKernelOneStepSelections f e.val, JetKernelOneStepColorFiber degree e.val S,
        M ⟨e,v⟩) ≤ counted e.val * (gain * lam^r) := by
    rw [Fintype.sum_sigma]
    apply (Finset.sum_le_sum (fun S _ => hM e S)).trans_eq
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, jetKernelOneStepSelections_card]
    simp only [Nat.cast_prod, counted, Finset.prod_mul_distrib]
    ring
  have hAll : (∑ e : V, ∑ v : Σ S : JetKernelOneStepSelections f e.val,
      JetKernelOneStepColorFiber degree e.val S, M ⟨e,v⟩) ≤
        (∑ e ∈ V, counted e) * (gain * lam^r) := by
    refine (Finset.sum_le_sum (fun e _ => hBound e)).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_coe_sort]
  refine (mul_le_mul_of_nonneg_left hAll (by positivity)).trans ?_
  have hCount : (lam^r / ((r+1).factorial : ℝ)) * (∑ e ∈ V, counted e) ≤
      (2 : ℝ)^n * lam^r := emittedNative_retainedCount_le f n hτ hτ₈ hlam
  convert mul_le_mul_of_nonneg_left hCount hg using 1 <;> ring

private theorem apply_emittedNative_scalarReserve {r n : ℕ} {a gain lam t B A y : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ gain) (hl : 0 ≤ lam)
    (hB : B ≤ t⁻¹^2 * A)
    (hy : ((r+1).factorial : ℝ)⁻¹ * y ≤ (gain * B) * (2 : ℝ)^n * lam^r) :
    a / ((r+1).factorial : ℝ) * y ≤ a * (gain * (2 : ℝ)^n * t⁻¹^2) * lam^r * A := by
  calc
    _ = a * (((r+1).factorial : ℝ)⁻¹ * y) := by ring
    _ ≤ a * ((gain * B) * (2 : ℝ)^n * lam^r) := mul_le_mul_of_nonneg_left hy ha
    _ = (a * (gain * (2 : ℝ)^n * lam^r)) * B := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)

/-- Sum the compatible contractions in a fixed complete degree vector
and at a fixed labelled source allocation. The position sum uses the
anchored child masses, and the complementary slot count contributes
one factor of the Gram-to-degree ratio for each contracted occurrence. -/
theorem emittedNative_degreeProfile_mass_le_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (ht : 0 < t) (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hInput : ∀ {m : ℕ}, m ≤ 2 → ∀ (typ : Fin m → Fin 3) n,
      let child := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(n+2) / s^2) * (∑' z, child z) ≤ t⁻¹^m * A n)
    {r n : ℕ} (degree : Fin (r+1) → ℕ) (typ : Fin 2 → Fin 3)
    (owner : Fin 2 → Fin (r+1)) :
    let P := EmittedNativeDegreeProfile degree n
    let d (v : P) := emittedNativeDegreeDatum v
    let pin (v : P) : Fin (d v).external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two (d v).nonconstant⟩
    let R (v : P) := emittedNativeAllocatedDatumRow g U (d v) (pin v) typ owner κ s
    let row (v : Σ v : P, CorrectionRetainedWord (pin v) 2) :=
      (sourceAllocationFactor owner / ((r+1).factorial : ℝ)) * R v.1 v.2
    Summable row ∧ (∑' v, row v) ≤ sourceAllocationFactor owner *
      (s^2 / (ρ*Real.sqrt s)^n * (2 : ℝ)^n * t⁻¹^2) * (Ci/Cg)^r * ∏ i, A (degree i) := by
  intro P d pin R row
  have hs := G.scale_pos
  choose count labels hList using emittedNative_allocation_enumeration owner
  let src (i : Fin (r+1)) := fun j => typ (labels i j).val
  have hc (i) : count i = Fintype.card {j : Fin 2 // owner j = i} := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels i)
  have hcard (i) : count i ≤ 2 := by
    rw [hc]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : {j : Fin 2 // owner j = i} → Fin 2) Subtype.val_injective
  have hcount : ∑ i, count i = 2 := by
    simp_rw [hc]
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
  let child (i : Fin (r+1)) :=
    correctionRelativeSourceMass U (0 : Fin (degree i+2)) (src i) κ s
  let B (i : Fin (r+1)) := (ρ * Real.sqrt s)^(degree i+2) * (∑' z, child i z) / s^2
  have hB₀ (i) : 0 ≤ B i := by
    unfold B
    apply div_nonneg (mul_nonneg (by positivity) _) (sq_nonneg _)
    apply tsum_nonneg
    intro z
    unfold child correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hB : (∏ i, B i) ≤ t⁻¹^2 * ∏ i, A (degree i) := by
    refine (Finset.prod_le_prod₀ (g := fun i => t⁻¹^(count i) * A (degree i)) (fun i _ => hB₀ i)
      (fun i _ => by
        unfold B
        rw [← div_mul_eq_mul_div]
        exact (hInput (hcard i) (src i) (degree i)).2)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcount]
  have hChild (i : Fin (r+1)) : Summable (child i) := (hInput (hcard i) (src i) (degree i)).1
  have hP (v : P) : Summable (R v) := (emittedNative_profileColor_mass_le_of_relativeChildren
    G hCi hCg hρ U hU degree v.1.val v.2.1 typ owner count labels (fun v i => hList i v)
    hChild).1 v.2.2
  let fac := sourceAllocationFactor owner / ((r+1).factorial : ℝ)
  have hf : 0 ≤ fac := div_nonneg (sourceAllocationFactor_le_one owner).1 (by positivity)
  have hR₀ (v : P) (z : CorrectionRetainedWord (pin v) 2) : 0 ≤ R v z := by
    unfold R emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    positivity
  have hS : Summable row ∧ (∑' v, row v) = fac * (∑ v : P, ∑' z, R v z) :=
    sum_weighted_fintype_sigma R fac hf hR₀ hP
  refine ⟨hS.1, ?_⟩
  rw [hS.2]
  let gain := s^2 / (ρ*Real.sqrt s)^n
  let lineRatio := Ci/Cg
  let τ := Real.sqrt Cg/ρ
  have hG : 0 ≤ gain := by unfold gain; positivity
  have hProd : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => hB₀ i
  have hT : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hl : 0 ≤ lineRatio := div_nonneg hCi hCg.le
  have hOne (ret : {ret // ret ∈ (jetKernelOneStepRetainedBox degree).filter (fun e => ∑ i, e i = n)})
      (S : JetKernelOneStepSelections (fun i => degree i+2) ret.val) :
      (∑ b, ∑' z, R ⟨ret,S,b⟩ z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i+2-ret.val i)) : ℝ) *
          ((gain * ∏ i, B i) * lineRatio^r * ∏ i, τ^(degree i+2-ret.val i)) := by
    have h := (emittedNative_profileColor_mass_le_of_relativeChildren G hCi hCg hρ U hU
      degree ret.val S typ owner count labels (fun v i => hList i v)
      hChild).2
    dsimp only at h
    have he := (Finset.mem_filter.mp ret.property).2
    rw [he] at h
    exact h.trans_eq (by
      change _ * (gain * lineRatio^r * ∏ i, τ^(degree i+2-ret.val i)) * (∏ i, B i) = _
      ring)
  have hSum := emittedNative_sum_profileCount degree (fun v => ∑' z, R v z)
    hT hτ hl (mul_nonneg hG hProd) hOne
  exact apply_emittedNative_scalarReserve (sourceAllocationFactor_le_one owner).1 hG hl hB hSum

end TiltedIsing.Impl.RG.Packet3

