-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkJointMass
import Mathlib.Tactic

/-! # Advancing the actual fixed-tuple Taylor norm -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private theorem weightedArityTsum_le {I : ℕ → Type*} (mass : (k : ℕ) → I k → ℝ)
    (hMass₀ : ∀ k i, 0 ≤ mass k i) (hMass : ∀ k, Summable (mass k))
    {r : ℝ} (hr : 0 < r) (A : ℕ → ℝ) (hA : Summable A)
    (h : ∀ k, (∑' i, mass k i) * r ≤ A k) :
    (∑' u : Σ k, I k, mass u.1 u.2) * r ≤ ∑' k, A k := by
  let fiber (k : ℕ) := ∑' i, mass k i
  have hw : Summable (fun k => fiber k * r) :=
    hA.of_nonneg_of_le (fun k => mul_nonneg (tsum_nonneg (hMass₀ k)) hr.le) h
  have hs : Summable (fun u : Σ k, I k => mass u.1 u.2) :=
    (summable_sigma_of_nonneg (fun u => hMass₀ u.1 u.2)).mpr
      ⟨hMass, (summable_mul_right_iff hr.ne').mp hw⟩
  rw [hs.tsum_sigma, ← tsum_mul_right]
  exact hw.tsum_le_tsum h hA

/-- The actual fixed-tuple word recurrence at one sampled shell, keeping
the self and branching masses available for sharper allocation bounds. -/
@[expose] def SourceRGFixedMarkWordStepAt
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ ρ : ℝ) : Prop :=
  ∀ {m : ℕ}, m ≠ 0 → ∀ {E : Finset CoefficientRgEdge} (e : Fin m → E),
    let f := sourceRGFixedMarkWordRow D g H V w j κ ρ e
    let next := sourceRGFixedMarkWordRow D g H V w (j + 1) κ ρ e
    let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
      sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e
    Summable f → Summable next ∧ (∑' z, next z) ≤
      ‖H.normalization j‖⁻¹ * (∑' z, f z) +
        (∑' d : JetKernelOneStepCanonicalSelfIndex, mass d.datum) +
        ∑' d : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), mass d.2

set_option backward.isDefEq.respectTransparency false in
/-- One actual sampled shell propagates the coordinate power series and
the coefficientwise word bound together. The order-zero rows use the
ordinary budget. The positive-order rows use the fixed-tuple budget,
so the cardinality of the support enters only through its radius. -/
theorem sourceRGSourceFieldDifference_step_of_countedTaylor
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m)
    (R : ℝ) (hR : 0 < R) (radius : Finset CoefficientRgEdge → NNReal)
    (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let U := sourceRGSourceFreeInput D g H V j
    let ζ := H.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let θ := (Cpoint / Cint) * s
    let u := (U.normAt κ ρ s).toReal
    let A (k m : ℕ) := (((Cint / Cgram) / 2) ^ (k + 1) / ((k + 2 : ℕ) * (k + 1 : ℕ))) *
      sourceRGFixedMarkAllocationRow θ u b (k + 2) m
    let series (k : ℕ) := ∀ (E : Finset CoefficientRgEdge) n α x, ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference
        D g H V (coefficientRgFirstStepSourceField w D.shell.p) k t n α x) p 0 (radius E)
    let budget (k : ℕ) (c : ℕ → ℝ) := ∀ {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
      let T := coefficientRgSourceTupleSupport e
      let eT (i : Fin m) : T := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let f := sourceRGFixedMarkWordRow D g H V w k κ ρ eT
      Summable f ∧ (∑' z, f z) * R ^ m ≤ c m
    U.FiniteAt κ ρ s → (Cint / Cgram) * u ≤ 1 / 4 →
    (1 / 2 : ℝ) ≤ ‖ζ‖ → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (Summable fun m => b (m + 1)) →
    (Summable fun v : ℕ × ℕ => A v.1 (v.2 + 1)) →
    series j → budget j b →
    series (j + 1) ∧ budget (j + 1)
      (fun m => (‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2) * b m + ∑' k, A k m) ∧
      SourceRGFixedMarkWordStepAt D g H V w j κ ρ := by
  classical
  intro s w U ζ a τ θ u A series budget hU hSmall hζ hSelf hBranch hbS hAS hIn hWord
  have hζ₀ : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hci := G.line_pos
  have hcg := G.gram_pos
  have hs := G.scale_pos
  let cs := 2 * jetKernelOneStepSelfConstant * τ ^ 2
  have hcs : 0 ≤ cs := mul_nonneg
    (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _)
  let unweighted (m : ℕ) := b m / R ^ m
  have hWord' {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :=
    And.intro (hWord hm e).1 ((le_div_iff₀ (pow_pos hR m)).mpr (hWord hm e).2)
  have hAnalytic (E : Finset CoefficientRgEdge) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference
        D g H V (coefficientRgFirstStepSourceField w D.shell.p) j t n α x) 0 :=
    let ⟨_, hp⟩ := hIn E n α x
    hp.analyticAt
  obtain ⟨hB, _⟩ := sourceRGFixedMarkIncomingDegree_of_summable D g H V w j κ hρ
    (fun hm e => (hWord hm e).1)
  have hNonneg {m r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
      (d : JetKernelOneStepColorDatum (r + 1)) :
      0 ≤ sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e :=
    sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le d e
  have hA₀ (k m : ℕ) : 0 ≤ A k m := by
    unfold A sourceRGFixedMarkAllocationRow
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro o _
    apply mul_nonneg (by unfold θ; positivity)
    apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact hb _
    · exact ENNReal.toReal_nonneg
  have hRadius (k m : ℕ) :
      sourceRGFixedMarkAllocationRow θ u unweighted (k + 2) m * R ^ m =
        sourceRGFixedMarkAllocationRow θ u b (k + 2) m := by
    rw [← sourceRGFixedMarkAllocationRow_mul_radius]
    have hb' (n : ℕ) : unweighted n * R ^ n = b n :=
      div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')
    simp only [hb']
  have hMass {E : Finset CoefficientRgEdge} {m : ℕ} (hm : m ≠ 0) (e : Fin m → E) :=
    sourceRGOutgoingFixedMarkTaylorMass_le_of_wordBudget Q Kf L M sites y D g H V j
      hρ hCpoint G hpoint unweighted hU hζ₀ hSelf hBranch hAnalytic (fun hn e => hWord' hn e) hm e
  have hForSupport (E : Finset CoefficientRgEdge) :
      let mass {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (e : Fin m → E) :=
        sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e
      (Summable fun v : JetKernelOneStepCanonicalSelfIndex × ℕ =>
        (∑ e : Fin (v.2 + 1) → E, mass v.1.datum e) * (radius E : ℝ) ^ (v.2 + 1)) ∧
      (Summable fun v : Σ k : ℕ, JetKernelOneStepColorDatum (k + 2) × ℕ =>
        (∑ e : Fin (v.2.2 + 1) → E, mass v.2.1 e) * (radius E : ℝ) ^ (v.2.2 + 1)) := by
    intro mass
    have hpack : (Fintype.card E : ℝ) * (radius E : ℝ) ≤ R := by simpa using hPack E
    let S := JetKernelOneStepCanonicalSelfIndex
    let I (k : ℕ) := JetKernelOneStepColorDatum (k + 2)
    let self (m : ℕ) (e : Fin m → E) (d : S) := mass d.datum e
    let branch (m : ℕ) (e : Fin m → E) (k : ℕ) (d : I k) := mass d e
    have hSelfBound (m : ℕ) (e : Fin (m + 1) → E) :
        Summable (self (m + 1) e) ∧
        (∑' d, self (m + 1) e d) * R ^ (m + 1) ≤ cs * b (m + 1) := by
      have h := hMass (Nat.succ_ne_zero m) e
      refine ⟨h.1, (mul_le_mul_of_nonneg_right h.2.1 (pow_nonneg hR.le _)).trans_eq ?_⟩
      change cs * (b (m + 1) / R ^ (m + 1)) * R ^ (m + 1) = _
      rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
    have hBranchBound (m : ℕ) (e : Fin (m + 1) → E) (k : ℕ) :
        Summable (branch (m + 1) e k) ∧ (∑' d, branch (m + 1) e k d) * R ^ (m + 1) ≤
          A k (m + 1) := by
      have h := (hMass (Nat.succ_ne_zero m) e).2.2 k
      refine ⟨h.1, (mul_le_mul_of_nonneg_right h.2 (pow_nonneg hR.le _)).trans_eq ?_⟩
      unfold A
      rw [mul_assoc, hRadius]
    exact ⟨sourceRGFixedMarkSupport_majorant_summable hR (NNReal.coe_nonneg _) hpack
      self (fun m => cs * b m) (fun _ e d => hNonneg e d.datum)
      (fun m => mul_nonneg hcs (hb m)) (hbS.mul_left cs) hSelfBound,
      sourceRGFixedMarkSupport_sigmaMajorant_summable hR (NNReal.coe_nonneg _) hpack
        branch A (fun _ e _ d => hNonneg e d) hA₀ hAS hBranchBound⟩
  have hOrdinary (E : Finset CoefficientRgEdge) :=
    sourceRGOrdinaryWickWordBudget_of_sampledBudgets Q Kf L M sites y D g H V j hρ G
      hpoint (E := E) (radius E) hU hSmall hζ₀ hSelf hBranch hAnalytic
  have hWickRows (E : Finset CoefficientRgEdge) {r m : ℕ}
      (d : JetKernelOneStepColorDatum (r + 1)) (hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (π : Equiv.Perm (Fin d.external)) :=
    sourceRGOutgoingFixedMarkWickRows_summable_of_fixedMarkBudget Q Kf L M sites y D g H V j hρ
      hCpoint G hpoint hU _ (E := E) hAnalytic hB d hm e h π
  have hExact : SourceRGFixedMarkWordStepAt D g H V w j κ ρ := by
    intro m hm E e f next mass hInSum
    exact sourceRGSourceFieldDifference_fixedMark_step_le_of_majorants D g H V w j
      G.kappa_nonneg hρ hζ (hr E) (hOrdinary E) (fun d hm e h π => hWickRows E d hm e h π)
      (hForSupport E).1 (hForSupport E).2 (hIn E) hm e hInSum
  refine ⟨?_, ?_, hExact⟩
  · intro E n α x
    exact (sourceRGSourceFieldDifference_series_and_readout_succ_of_fixedMarkMajorants
      D g H V w j G.kappa_nonneg hρ hζ₀ (hr E) (hOrdinary E) (fun d hm e h π => hWickRows E d hm e h π)
      (hForSupport E).1 (hForSupport E).2 (hIn E) n α x).1
  · intro m hm e T eT f
    have h := hExact hm eT (hWord hm e).1
    have hScalar := hMass hm eT
    let br (k : ℕ) :=
      ∑' d : JetKernelOneStepColorDatum (k + 2), sourceRGOutgoingFixedMarkTaylorDatumMass
        D g H V w j κ ρ d eT
    have hBound (k : ℕ) : br k * R ^ m ≤ A k m :=
      (mul_le_mul_of_nonneg_right (hScalar.2.2 k).2 (pow_nonneg hR.le _)).trans_eq (by
        unfold A
        rw [mul_assoc, hRadius])
    have hMainS : Summable (fun k => A k m) := by
      have hh := hAS.prod_symm.prod_factor (m - 1)
      simpa only [Prod.swap, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)] using hh
    have hBrS : (∑' u : Σ k : ℕ, JetKernelOneStepColorDatum (k + 2),
        sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ u.2 eT) * R ^ m ≤ ∑' k, A k m :=
      weightedArityTsum_le (fun k d => sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d eT)
        (fun _ d => hNonneg eT d) (fun k => (hScalar.2.2 k).1) (pow_pos hR m) (fun k => A k m)
        hMainS hBound
    have hSelfS : (∑' d : JetKernelOneStepCanonicalSelfIndex,
          sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d.datum eT) * R ^ m ≤ cs * b m :=
      (mul_le_mul_of_nonneg_right hScalar.2.1 (pow_nonneg hR.le _)).trans_eq (by
        change cs * (b m / R ^ m) * R ^ m = _
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')])
    have hCarry := mul_le_mul_of_nonneg_left (hWord hm e).2 (inv_nonneg.mpr (norm_nonneg ζ))
    have hStep := mul_le_mul_of_nonneg_right h.2 (pow_nonneg hR.le m)
    rw [add_mul, add_mul, mul_assoc] at hStep
    refine ⟨h.1, hStep.trans ?_⟩
    have hrhs := add_le_add (add_le_add hCarry hSelfS) hBrS
    exact hrhs.trans_eq (by unfold cs; ring)

end TiltedIsing.Impl.RG

end
