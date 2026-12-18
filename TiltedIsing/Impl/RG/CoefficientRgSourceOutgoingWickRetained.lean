-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickEngineering
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMajorant
import Mathlib.Tactic

/-! # Summing the source basis and retained counts of the Wick Taylor rows -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The radius-weighted sum of the norms of the signed Wick Taylor
coefficients at one retained word, in outgoing engineering units.
The retained-degree factorial gives the degree norm's convention.
The arity factorial stays in the same position as in the field step. -/
@[expose] noncomputable def sourceRGOutgoingWickBasisMass
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (ρ s : ℝ) (ζ : ℂ) (R : ℝ) (m : ℕ) : ℝ :=
  (ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
    (s ^ jetWordOrder α / (d.external.factorial : ℝ))) *
    ((∑ e : Fin m → E, ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
      ∑ π : Equiv.Perm (Fin d.external), ∑' z,
        ‖coefficientRgSourceTaylorReadout
          (fun t => sourceRGOutgoingWickTerm G d (fun _ => input t) α x (π, z, h)) e‖) * R ^ m)

private theorem sourceRGOutgoingWickBasisMass_nonneg
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    {ρ s : ℝ} (ζ : ℂ) {R : ℝ} (m : ℕ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hR : 0 ≤ R) :
    0 ≤ sourceRGOutgoingWickBasisMass G d input α x ρ s ζ R m := by
  unfold sourceRGOutgoingWickBasisMass
  positivity

private theorem contractionHistory_steps_le {q l : ℕ} (h : ContractionHistory q l) : l ≤ q := by
  induction l generalizing q with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      obtain ⟨i, j, h⟩ := h
      exact Nat.succ_le_succ (ih h)

private theorem wickHistory_arity_le_pairs {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : r ≤ d.pairs := by
  have hc := wickSpanningTrees_card h.1.property
  have ht := contractionHistory_steps_le h.2.val
  rw [Fintype.card_fin] at hc
  rw [Finset.length_toList] at ht
  change h.1.val.card ≤ d.pairs at ht
  omega

private theorem sourceAllocation_profile_radius {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ) (A : I → ℕ → ℝ) (radius : ℝ) :
    (∑ c ∈ (Finset.univ : Finset I).piAntidiag m, ∏ i, A i (c i)) * radius ^ m =
      ∑ c ∈ (Finset.univ : Finset I).piAntidiag m, ∏ i, A i (c i) * radius ^ (c i) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hc).1]

set_option backward.isDefEq.respectTransparency false in
/-- The sum at fixed complete and retained degrees is bounded by
the corresponding term of the counted branching majorant. There
are at most `|E|^m` ordered source tuples, and the radius is
distributed to the children using the exact allocation profile. -/
theorem sourceRGOutgoingWickBasisMass_retained_sum_le_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ d m, 0 ≤ B d m)
    {E : Finset CoefficientRgEdge} {R : ℝ} (hR : 0 ≤ R)
    {r m : ℕ} (degree : Fin (r + 1) → ℕ)
    (retained : {e // e ∈ jetKernelOneStepRetainedBox degree}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n a u) 0) →
    (R ^ m ≠ 0 → SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m) →
    H.normalization j ≠ 0 →
    let input (t : CoefficientRgFiniteSource E) := sourceRGRawAdd
      (sourceRGSourceFreeInput D g H V j).value
      (sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) j t)
    let a := 1 / Real.sqrt (2 * ‖H.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained.val
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained.val S b
    let A (i : Fin (r + 1)) (m : ℕ) :=
      ((s ^ 2)⁻¹ * ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) *
        (if m = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s (degree i)).toReal
          else B (degree i + 2) m)) * ((E.card : ℝ) * R) ^ m
    ∀ (α : ∀ S b, Fin (datum S b).external → JetLeg)
      (x : ∀ S b, Fin (datum S b).external → ℤ × ℤ),
    (∑ S, ∑ b, sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) (datum S b) input
      (α S b) (x S b) ρ s (H.normalization j) R m) ≤
      (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ (retained.val i) *
        τ ^ (degree i + 2 - retained.val i)) *
      ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, A i (c i) := by
  classical
  intro s w hAnalytic hMarked hζ input a τ I datum A α x
  have hs : 0 < s := G.scale_pos
  have hline := G.line_pos
  have hgram := G.gram_pos
  have hRight : 0 ≤
      (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ (retained.val i) *
        τ ^ (degree i + 2 - retained.val i)) *
      ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, A i (c i) := by
    have hA (i l) : 0 ≤ A i l := by
      dsimp only [A]
      apply mul_nonneg _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) _)
      apply mul_nonneg (by positivity)
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact hB _ _
    refine mul_nonneg ?_ (Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun i _ => hA i (c i))
    dsimp only [a, τ]
    positivity
  by_cases hRadius : R ^ m = 0
  · simpa only [sourceRGOutgoingWickBasisMass, hRadius, mul_zero, Finset.sum_const_zero] using hRight
  by_cases h : ∃ (S : I) (b : JetKernelOneStepColorFiber degree retained.val S),
      Nonempty (JetKernelOneStepWickHistories (datum S b).family.blackVertex
        (datum S b).family.whiteVertex)
  · obtain ⟨S₀, b₀, ⟨t₀⟩⟩ := h
    let d₀ := datum S₀ b₀
    let q := d₀.pairs
    let k := d₀.external / 2
    have hEven := d₀.external_even
    have hEvenEq : 2 * k = d₀.external := by
      rcases hEven with ⟨l, hl⟩
      dsimp only [k]
      omega
    have hExternal (S b) : (datum S b).external = 2 * k := by
      rw [(datum S b).external_eq, hEvenEq, d₀.external_eq]
      rfl
    have hRetained : (∑ i, retained.val i) = 2 * k := by
      rw [hEvenEq, d₀.external_eq]
      rfl
    have hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k := by
      have h := d₀.total_degree
      change (∑ i, (degree i + 2)) = q + q + d₀.external at h
      omega
    have hLe (i) : retained.val i ≤ degree i + 2 := by
      have h := (Fintype.mem_piFinset.mp retained.property) i
      exact Nat.le_of_lt_succ (Finset.mem_range.mp h)
    have hTree := wickHistory_arity_le_pairs d₀ t₀
    let ζ := H.normalization j
    let C := ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
    let W (i : Fin (r + 1)) (l : ℕ) := (s ^ 2)⁻¹ * ρ ^ (degree i + 2) *
      (Real.sqrt s) ^ (degree i + 2) *
        (if l = 0 then ((sourceRGSourceFreeInput D g H V j).degreeNorm κ s (degree i)).toReal
          else B (degree i + 2) l)
    let T (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) (e : Fin m → E) :=
      (s ^ jetWordOrder (α S b) / ((datum S b).external.factorial : ℝ)) *
        ∑ h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex,
          ∑ π : Equiv.Perm (Fin (datum S b).external), ∑' z,
            ‖coefficientRgSourceTaylorReadout (fun t =>
              sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
                (fun _ => input t) (α S b) (x S b) (π, z, h)) e‖
    let K := (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ (retained.val i) *
        τ ^ (degree i + 2 - retained.val i))
    have hC (e : Fin m → E) : C * (∑ S, ∑ b, T S b e) ≤
        K * ∑ c ∈ (Finset.univ : Finset (Fin (r + 1))).piAntidiag m, ∏ i, W i (c i) := by
      have hh := sourceRGOutgoingWickTerms_halfScale_sum_le_of_sampledBudgets
        Q Kf L M sites y D g H V j hρ G hpoint hU B e degree retained.val
        hTotal hRetained hLe hTree hζ hAnalytic (hMarked hRadius) α x
      refine le_trans (le_of_eq ?_) hh
      simp only [T, C, ζ, input, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro π _
      dsimp only [s, datum, w]
      have hs' : infraredScale D.shell j ≠ 0 := hs.ne'
      field_simp [hs']
      <;> ring
    have hMass (S b) : sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) (datum S b) input
        (α S b) (x S b) ρ s ζ R m = (C * ∑ e, T S b e) * R ^ m := by
      unfold sourceRGOutgoingWickBasisMass
      rw [show (datum S b).external / 2 = k by rw [hExternal]; omega]
      have hf := hExternal S b
      rw [show (ρ ^ (datum S b).external : ℝ) = ρ ^ (2 * k) by rw [hf],
        show (s / 2) ^ (((datum S b).external : ℝ) / 2 - 2) =
          (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 2) by rw [hf]]
      dsimp only [T, C]
      rw [← Finset.mul_sum]
      ring
    change (∑ S, ∑ b, sourceRGOutgoingWickBasisMass (sourceRGPairing D g j) (datum S b)
      input (α S b) (x S b) ρ s ζ R m) ≤ _
    refine (le_of_eq (Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun b _ => hMass S b)).trans ?_
    have hSum : (∑ S, ∑ b, (C * ∑ e, T S b e) * R ^ m) =
        (∑ e, C * ∑ S, ∑ b, T S b e) * R ^ m := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      calc
        (∑ S, ∑ b, ∑ e, T S b e) = ∑ S, ∑ e, ∑ b, T S b e :=
          Finset.sum_congr rfl (fun S _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [hSum]
    refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun e _ => hC e) (pow_nonneg hR _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Nat.cast_pow]
    have hProduct := sourceAllocation_profile_radius m W ((E.card : ℝ) * R)
    change _ = K * _
    rw [← hProduct, mul_pow]
    ring
  · refine le_trans (le_of_eq ?_) hRight
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro b _
    haveI : IsEmpty (JetKernelOneStepWickHistories (datum S b).family.blackVertex
        (datum S b).family.whiteVertex) := ⟨fun t => h ⟨S, b, ⟨t⟩⟩⟩
    simp only [sourceRGOutgoingWickBasisMass, Finset.sum_of_isEmpty, Finset.sum_const_zero,
      zero_mul, mul_zero]

end TiltedIsing.Impl.RG

end
