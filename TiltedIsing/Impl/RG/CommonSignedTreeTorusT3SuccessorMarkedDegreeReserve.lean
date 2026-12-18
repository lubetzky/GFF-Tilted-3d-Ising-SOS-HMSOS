-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedDomination
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SectorTransfer
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeDegreeMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLinearChart
import Mathlib.Tactic

/-! # Degree reserve for the ordered marked roots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- At a fixed output degree, keep (3/4) of the incoming degree weight
in the counted arity bound. The same Gram reserve works for the self and
branching terms. -/
private theorem retainedCount_le_of_degreeReserve {r : ℕ}
    (f : Fin (r+1) → ℕ) (n : ℕ) {τ lam : ℝ}
    (hτ : 0 ≤ τ) (hReserve : (3/4 : ℝ) + 4*τ ≤ 1) (hLam : 0 ≤ lam) :
    let box := Fintype.piFinset (fun i => Finset.range (f i + 1))
    let retained := box.filter (fun e => ∑ i, e i = n)
    let count (e : Fin (r+1) → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ∏ i, ((f i).choose (e i) : ℝ) * τ ^ (f i-e i)
    ((r+1).factorial : ℝ)⁻¹ * (∑ e ∈ retained, count e) * lam^r ≤ (4/3 : ℝ)^n * lam^r := by
  intro box retained count
  let weight (e : Fin (r+1) → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
      ∏ i, ((f i).choose (e i) : ℝ) * (3/4 : ℝ)^(e i) * τ^(f i-e i)
  have hEq (e : Fin (r+1) → ℕ) (he : e ∈ retained) : (3/4 : ℝ)^n * count e = weight e := by
    have hsum := (Finset.mem_filter.mp he).2
    unfold count weight
    simp_rw [mul_right_comm (((f _).choose (e _) : ℝ)) _ (τ^_)]
    rw [Finset.prod_mul_distrib (f := fun i => ((f i).choose (e i) : ℝ) * τ^(f i-e i))
      (g := fun i => (3/4 : ℝ)^e i), Finset.prod_pow_eq_pow_sum, hsum]
    ring
  have hSum : (3/4 : ℝ)^n * (∑ e ∈ retained, count e) ≤ ∑ e ∈ box, weight e := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have hAll : jetKernelOneStepCountedBranching f (3/4) τ lam ≤ 4*lam^r := by
    cases r with
    | zero =>
      have hf : f = fun _ => f 0 := funext fun i => congrArg f (Fin.ext (by omega))
      rw [hf]
      simpa only [pow_zero, mul_one] using
        finiteVolumeBBF_countedSingle_le (f 0) (3/4) τ lam (by norm_num) hτ
          (by linarith only [hτ, hReserve])
    | succ r =>
      have h := jetKernelOneStep_counted_branching_reserve f (by omega) (3/4) τ lam
        (by norm_num) hτ hLam hReserve
      change jetKernelOneStepCountedBranching f (3/4) τ lam ≤ _ at h
      rw [Nat.add_sub_cancel] at h
      refine h.trans ?_
      have hOne : 1 ≤ ((r+1+1 : ℕ) : ℝ) * ((r+1 : ℕ) : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ r+1+1))
          (by exact_mod_cast (by omega : 1 ≤ r+1))
      have hd : (4 : ℝ) / (((r+1+1 : ℕ) : ℝ) * ((r+1 : ℕ) : ℝ)) ≤ 4 :=
        div_le_self (by norm_num) hOne
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
        (mul_le_mul_of_nonneg_right hd (pow_nonneg hLam _))
  change (4 * lam^r / ((r+1).factorial : ℝ)) * (∑ e ∈ box, weight e) ≤ _ at hAll
  have h := (mul_le_mul_of_nonneg_left hSum
    (show 0 ≤ 4 * lam^r / ((r+1).factorial : ℝ) by positivity)).trans hAll
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (3/4 : ℝ)^n by positivity)
  calc
    _ = (4 * lam^r / ((r+1).factorial : ℝ)) *
        ((3/4 : ℝ)^n * (∑ e ∈ retained, count e)) := by ring
    _ ≤ 4*lam^r := h
    _ = _ := by
      have hPower : (3/4 : ℝ)^n * (4/3 : ℝ)^n = 1 := by
        rw [← mul_pow, show (3/4 : ℝ)*(4/3) = 1 by norm_num, one_pow]
      calc
        _ = 4 * ((3/4 : ℝ)^n * (4/3 : ℝ)^n) * lam^r := by rw [hPower, mul_one]
        _ = _ := by ring

private theorem sum_profileCount_le_of_degreeReserve {r n : ℕ} (degree : Fin (r+1) → ℕ)
    (M : EmittedNativeDegreeProfile degree n → ℝ)
    {τ lam gain : ℝ} (hτ : 0 ≤ τ) (hReserve : (3/4 : ℝ) + 4*τ ≤ 1) (hlam : 0 ≤ lam) (hg : 0 ≤ gain)
    (hM : ∀ (ret : {ret // ret ∈ (jetKernelOneStepRetainedBox degree).filter (fun e => ∑ i, e i = n)})
      (S : JetKernelOneStepSelections (fun i => degree i + 2) ret.val),
      (∑ b, M ⟨ret,S,b⟩) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i+2-ret.val i)) : ℝ) *
          (gain * lam^r * ∏ i, τ^(degree i+2-ret.val i))) :
    ((r+1).factorial : ℝ)⁻¹ * (∑ v, M v) ≤ gain * (4/3 : ℝ)^n * lam^r := by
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
  have hCount := retainedCount_le_of_degreeReserve f n hτ hReserve hlam
  change ((r+1).factorial : ℝ)⁻¹ * (∑ e ∈ V, counted e) * lam^r ≤ _ at hCount
  calc
    _ = gain * (((r+1).factorial : ℝ)⁻¹ * (∑ e ∈ V, counted e) * lam^r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCount hg).trans_eq (by ring)

/-- Sum the compatible contractions in a fixed complete degree vector
and at a fixed labelled source allocation. The position sum uses the
anchored child masses, and the complementary slot count contributes
one factor of the Gram-to-degree ratio for each contracted occurrence. -/
private theorem degreeProfile_mass_le_of_degreeReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ t : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hReserve : (3/4 : ℝ) + 4*(Real.sqrt Cg / ρ) ≤ 1)
    (A : ℕ → ℝ)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hInput : ∀ {l : ℕ}, l ≤ m → ∀ (typ : Fin l → Fin 3) n,
      let child := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(n+2) / s^2) * (∑' z, child z) ≤ t⁻¹^l * A n)
    {r n : ℕ} (degree : Fin (r+1) → ℕ) (typ : Fin m → Fin 3)
    (owner : Fin m → Fin (r+1)) :
    let P := EmittedNativeDegreeProfile degree n
    let d (v : P) := emittedNativeDegreeDatum v
    let pin (v : P) : Fin (d v).external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two (d v).nonconstant⟩
    let R (v : P) := emittedNativeAllocatedDatumRow g U (d v) (pin v) typ owner κ s
    let row (v : Σ v : P, CorrectionRetainedWord (pin v) m) :=
      (sourceAllocationFactor owner / ((r+1).factorial : ℝ)) * R v.1 v.2
    Summable row ∧ (∑' v, row v) ≤ sourceAllocationFactor owner *
      (s^2 / (ρ*Real.sqrt s)^n * (4/3 : ℝ)^n * t⁻¹^m) * (Ci/Cg)^r * ∏ i, A (degree i) := by
  intro P d pin R row
  have hs := G.scale_pos
  choose count labels hList using emittedNative_allocation_enumeration owner
  let src (i : Fin (r+1)) := fun j => typ (labels i j).val
  have hc (i) : count i = Fintype.card {j : Fin m // owner j = i} := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels i)
  have hcard (i) : count i ≤ m := by
    rw [hc]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : {j : Fin m // owner j = i} → Fin m) Subtype.val_injective
  have hcount : ∑ i, count i = m := by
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
  have hB : (∏ i, B i) ≤ t⁻¹^m * ∏ i, A (degree i) := by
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
  have hR₀ (v : P) (z : CorrectionRetainedWord (pin v) m) : 0 ≤ R v z := by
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
  have hSum := sum_profileCount_le_of_degreeReserve degree (fun v => ∑' z, R v z)
    hT hReserve hl (mul_nonneg hG hProd) hOne
  have hOwner := (sourceAllocationFactor_le_one owner).1
  calc
    _ = sourceAllocationFactor owner * (((r+1).factorial : ℝ)⁻¹ * (∑ v, ∑' z, R v z)) := by ring
    _ ≤ sourceAllocationFactor owner * ((gain * ∏ i, B i) * (4/3 : ℝ)^n * lineRatio^r) :=
      mul_le_mul_of_nonneg_left hSum (sourceAllocationFactor_le_one owner).1
    _ = (sourceAllocationFactor owner * gain * (4/3 : ℝ)^n * lineRatio^r) * ∏ i, B i := by ring
    _ ≤ (sourceAllocationFactor owner * gain * (4/3 : ℝ)^n * lineRatio^r) *
        (t⁻¹^m * ∏ i, A (degree i)) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by unfold gain lineRatio; ring

/-- The absolute native series at a fixed emitted degree has the same
order margin as the corrected vacuum sum. The loss apart from the
source reserve is exactly the engineering factor of the emitted sector. -/
private theorem nativeSeries_mass_le_of_degreeReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hReserve : (3/4 : ℝ) + 4*(Real.sqrt Cg / ρ) ≤ 1)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hSector : ∀ {l : ℕ}, l ≤ m → ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin m → Fin 3) (n : ℕ) :
    let row := physicalT2_nativeSeriesRow g U κ s typ n
    let J := Σ l : Fin (m+1), Fin l.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow U u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = min 1 ((x-ordinary)/(1+total)) ∧ Summable row ∧
      (∑' u, row u) ≤ (2 : ℝ)^m*(s^2 / (ρ*Real.sqrt s)^n * (4/3 : ℝ)^n * t⁻¹^m)*x /
        (1-2*(Ci/Cg)*x) := by
  intro row J total ordinary
  obtain ⟨t,A,ht,ht₁,htEq,hA,hAs,hAx,hInput⟩ :=
    physicalT2_inputReserve_of_sectorMass m U κ hρ G.scale_pos hSector hOrd
  have hx : 0 ≤ x := (tsum_nonneg hA).trans hAx
  let X (_r : ℕ) (_owner : Fin m → Fin (_r+1)) (degree : Fin (_r+1) → ℕ) :=
    Σ v : EmittedNativeDegreeProfile degree n, PhysicalT2NativeDatumWord m v
  let C := s^2 / (ρ*Real.sqrt s)^n * (4/3 : ℝ)^n * t⁻¹^m
  have hs := G.scale_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have h0 (u) : 0 ≤ row u := by
    unfold row physicalT2_nativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2.1).1 (by positivity)) (by positivity)
  have h := physicalT2_jointMass_le_of_degreeMass X row h0 hC (div_nonneg hCi hCg.le)
    hx hsmall A hA hAs hAx (fun r owner degree =>
      degreeProfile_mass_le_of_degreeReserve G hCi hCg hρ hReserve A U hU
        hInput degree typ owner)
  exact ⟨t,ht,ht₁,htEq,h.1,h.2⟩

private theorem summable_emittedDegrees_of_massBounds
    {Z : ℕ → Type} {I : Type} (row : (k : ℕ) → Z k × I → ℝ)
    (hRow₀ : ∀ k z, 0 ≤ row k z) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (K : ℝ)
    (hRow : ∀ k, Summable (row k) ∧
      (∑' z, row k z) ≤ s^2 / (ρ*Real.sqrt s)^(k+2) * ((4/3 : ℝ)^(k+2)*K)) :
    Summable (fun u : ((Σ k, Z k) × I) =>
      (11*ρ/15)^(u.1.1+2) * s^(((u.1.1+2 : ℕ) : ℝ)/2-2) * row u.1.1 (u.1.2,u.2)) := by
  let W (k : ℕ) := (11*ρ/15)^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2)
  let weighted (u : Σ k, Z k × I) := W u.1 * row u.1 u.2
  have hW (k : ℕ) : 0 ≤ W k := by unfold W; positivity
  have hNonneg (u : Σ k, Z k × I) : 0 ≤ weighted u :=
    mul_nonneg (hW _) (hRow₀ _ _)
  have hGeom : Summable (fun k : ℕ => ((44/45 : ℝ)^(k+2))*K) :=
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (44/45 : ℝ)) (by norm_num)).comp_injective
      (show Function.Injective (· + 2 : ℕ → ℕ) from fun _ _ h => Nat.add_right_cancel h)).mul_right _
  have hFiber (k : ℕ) : Summable (fun z : Z k × I => weighted ⟨k,z⟩) := by
    change Summable (fun z : Z k × I => W k * row k z)
    exact (hRow k).1.mul_left (W k)
  have hTotals : Summable (fun k : ℕ => ∑' z : Z k × I, weighted ⟨k,z⟩) := by
    apply hGeom.of_nonneg_of_le (fun k => tsum_nonneg fun z => hNonneg ⟨k,z⟩)
    intro k
    change (∑' z, W k * row k z) ≤ _
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (hRow k).2 (hW k)).trans_eq ?_
    have hWeight : W k = (11*ρ/15*Real.sqrt s)^(k+2) / s^2 := by
      unfold W
      rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
      ring
    have hPow : (11*ρ/15*Real.sqrt s)^(k+2) / (ρ*Real.sqrt s)^(k+2) * (4/3 : ℝ)^(k+2) =
        (44/45 : ℝ)^(k+2) := by
      rw [← div_pow, ← mul_pow]
      congr 1
      field_simp [hρ.ne', (Real.sqrt_pos.2 hs).ne']
      ring
    have hCancel :
        ((11*ρ/15*Real.sqrt s)^(k+2) / s^2) * (s^2 / (ρ*Real.sqrt s)^(k+2)) =
          (11*ρ/15*Real.sqrt s)^(k+2) / (ρ*Real.sqrt s)^(k+2) := by
      rw [div_mul_div_comm, mul_comm (s^2) ((ρ*Real.sqrt s)^(k+2)),
        mul_div_mul_right _ _ (pow_ne_zero _ hs.ne')]
    rw [hWeight, ← mul_assoc, ← mul_assoc, hCancel, hPow]
  have hSum : Summable weighted := (summable_sigma_of_nonneg hNonneg).mpr ⟨hFiber, hTotals⟩
  let e : ((Σ k, Z k) × I) ≃ (Σ k, Z k × I) :=
    { toFun := fun z => ⟨z.1.1,z.1.2,z.2⟩
      invFun := fun z => (⟨z.1,z.2.1⟩,z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.summable_iff.mpr hSum

/-- Absolute ordered-root summability at `11/15` of the incoming
degree weight. This leaves room for the successor's near-unit field
conversion at the original degree weight. -/
theorem physicalT3_emittedEnvelope_summable_of_degreeReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ x : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hGram : 4*(Real.sqrt Cg/ρ) ≤ 1/4)
    (hSmall : 2*(Ci/Cg)*x < 1) (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a y,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => y j+t)‖ =
        ‖B w n a y‖)
    (hSector : ∀ {l : ℕ}, l ≤ m → ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin m → Fin 3) :
    Summable (fun z : (Σ k, CorrectionPositiveWord k m) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g B typ κ (11*ρ/15) s z.1 z.2) := by
  have hs := G.scale_pos
  let J := Σ l : Fin (m+1), Fin l.val → Fin 3
  let marked := ∑' z, correctionSectorRow B typ κ ρ s z
  let ordinary := ∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z
  let t := min 1 ((x-ordinary)/(1+∑ u : J, ∑' z, correctionSectorRow B u.2 κ ρ s z))
  let K := (2 : ℝ)^m * t⁻¹^m * x / (1 - 2*(Ci/Cg)*x)
  let row (k : ℕ) (z : CorrectionPositiveWord k m × OrderedFieldRoot) :=
    correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
      (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j),typ j)) (k+2)
      (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
  let W (k : ℕ) (v : ℝ) := v^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2)
  have hF (k : ℕ) (v : ℝ) : W k v = (v * Real.sqrt s)^(k+2) / s^2 := by
    unfold W
    rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
    ring
  have hSector₀ (z : Σ k, CorrectionPositiveWord k m) :
      0 ≤ correctionSectorRow B typ κ ρ s z :=
    physicalT2_sectorRow_nonneg B typ hρ.le hs z
  have hRow (k : ℕ) : Summable (row k) ∧
      (∑' z, row k z) ≤ s^2 / (ρ*Real.sqrt s)^(k+2) * ((4/3 : ℝ)^(k+2)*(marked+K)) := by
    obtain ⟨t', _, _, ht', hSeries, hBound⟩ := nativeSeries_mass_le_of_degreeReserve
      G hCi hCg hρ (by linarith only [hGram]) hSmall B hB hSector hOrd typ (k+2)
    change t' = t at ht'
    subst t'
    let Z := CorrectionPositiveWord k m
    let R := JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r, JetKernelOneStepColorDatum (r+2))
    let carry := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
    let contracted (u : Z × R) := row k (u.1,.inr u.2)
    have hC := physicalT2_contractedRoots_mass_le_of_series g B κ s hs.le typ
      (by omega : 0 < k+2) hSeries
    have hw : 0 < W k ρ := by unfold W; positivity
    have hCarry : Summable carry :=
      (summable_mul_left_iff hw.ne').mp (((summable_sigma_of_nonneg hSector₀).mp
        (hSector le_rfl typ)).1 k)
    obtain ⟨hRow, hSum⟩ := nativeSplitSum_mass carry contracted (row k) hCarry hC.1
      (by intro z; rcases z with ⟨z, _ | _⟩ <;> rfl)
    let emb (z : Z) : Σ j, CorrectionPositiveWord j m := ⟨k,z⟩
    have hEmb : Function.Injective emb := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hCarryBound : W k ρ * (∑' z, carry z) ≤ marked := by
      rw [← tsum_mul_left]
      exact tsum_comp_le_tsum_of_inj (hSector le_rfl typ) hSector₀ hEmb
    have hCarryB : (∑' z, carry z) ≤ s^2 / (ρ*Real.sqrt s)^(k+2) * marked := by
      calc
        _ ≤ marked / W k ρ := (le_div_iff₀' hw).mpr hCarryBound
        _ = _ := by rw [hF, div_div_eq_mul_div]; ring
    have hD : (∑' u, contracted u) ≤ s^2 / (ρ*Real.sqrt s)^(k+2) * ((4/3 : ℝ)^(k+2)*K) :=
      hC.2.trans (hBound.trans_eq (by unfold K; ring))
    refine ⟨hRow, ?_⟩
    rw [hSum]
    calc
      _ ≤ _ := add_le_add hCarryB hD
      _ ≤ _ := by
        have hMarked : 0 ≤ marked := tsum_nonneg hSector₀
        have hPow : 1 ≤ (4/3 : ℝ)^(k+2) := one_le_pow₀ (by norm_num)
        rw [mul_add, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hMarked hPow) (by positivity)) le_rfl
  have hRow₀ (k : ℕ) (z : CorrectionPositiveWord k m × OrderedFieldRoot) : 0 ≤ row k z :=
    mul_nonneg (by unfold correctionRetainedWordWeight; positivity) (vacuumPlanar_rootEnvelope_nonneg ..)
  have h := summable_emittedDegrees_of_massBounds row hRow₀ hρ hs (marked+K) hRow
  refine h.congr (fun z => ?_)
  unfold row vacuumPlanarCorrectionSectorRoot
  exact (mul_assoc _ _ _).symm

end TiltedIsing.Impl.RG.Packet3
