-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkReadout

/-! # Taylor series from the engineered outgoing Wick mass -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- At a fixed Taylor order, the actual signed Wick rows are
absolutely summable across the internal positions, retained permutations,
and compatible histories. This includes the sampled ordinary row at zero. -/
theorem sourceRGOutgoingWickTerm_taylorMass_summable_of_sampledBudgets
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
    (B : ℕ → ℕ → ℝ) {E : Finset CoefficientRgEdge} {m r : ℕ} (e : Fin m → E)
    (d : JetKernelOneStepColorDatum (r + 1))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n a u) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ B m →
    let input (t : CoefficientRgFiniteSource E) := sourceRGRawAdd
      (sourceRGSourceFreeInput D g H V j).value
      (sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) j t)
    Summable fun u : SourceRGOutgoingWickIndex d =>
      ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
        (fun _ => input t) α x u) e‖ := by
  classical
  intro w hAnalytic hMarked input
  let pin : Fin d.external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
  let order (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    (Fintype.equivFin {l : Fin m // owner l = i}).symm
  let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let T := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let f (u : SourceRGOutgoingWickIndex d) :=
    ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
      (fun _ => input t) α x u) e‖
  have hf (π : Equiv.Perm (Fin d.external)) (h : T) : Summable (fun z : I => f (π, z, h)) :=
    (sourceRGOutgoingWickTerm_taylorMass_le_of_sampledBudgets Q Kf L M sites y D g H V j
      hρ G hpoint hU B e d h pin α x π order hAnalytic hMarked).1
  apply (summable_prod_of_nonneg (fun u : SourceRGOutgoingWickIndex d => norm_nonneg _)).mpr
  refine ⟨?_, Summable.of_finite⟩
  intro π
  apply (Equiv.prodComm T I).summable_iff.mp
  apply (summable_prod_of_nonneg (fun u : T × I => (show 0 ≤ f (π, u.2, u.1) from norm_nonneg _))).mpr
  exact ⟨hf π, Summable.of_finite⟩

/-- A finite incoming support, a single retained word and a summable
engineered Wick mass give the power series of the actual signed
contraction. The output weight is constant across source orders. -/
theorem sourceRGRawColorContraction_hasPowerSeries_of_wickBasisMass
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0)
    {R : NNReal} (hR : 0 < R) :
    let f (u : SourceRGOutgoingWickIndex d) (A : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm G d (fun _ => input A) α x u
    (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 (R : ℝ))) →
    (∀ m (e : Fin m → E), Summable fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) →
    Summable (sourceRGOutgoingWickBasisMass G d input α x ρ s ζ R) →
    ∃ P : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall (fun A => sourceRGRawColorContraction G (r + 1) d
        (fun _ => input A) d.external α x) P 0 R ∧
      (∀ m, (ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
          ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (s ^ jetWordOrder α / (d.external.factorial : ℝ))) *
          (‖P m‖ * (R : ℝ) ^ m) ≤
        sourceRGOutgoingWickBasisMass G d input α x ρ s ζ R m) ∧
      ∀ {m : ℕ} (e : Fin m → E),
        coefficientRgSourceTaylorReadout (fun A =>
          sourceRGRawColorContraction G (r + 1) d (fun _ => input A) d.external α x) e =
          ∑' u, coefficientRgSourceTaylorReadout (f u) e := by
  classical
  intro f hf hRows hMass
  let C := ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
    (s ^ jetWordOrder α / (d.external.factorial : ℝ))
  have hFac : (((r + 1).factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hC : 0 < C := by
    have hN : 0 < ‖ζ⁻¹ ^ (d.external / 2)‖ :=
      norm_pos_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
    have hF : 0 < ‖((r + 1).factorial : ℂ)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hFac)
    dsimp only [C]
    positivity
  let M := sourceRGOutgoingWickBasisMass G d input α x ρ s ζ R
  let B (m : ℕ) (u : SourceRGOutgoingWickIndex d) :=
    (∑ e : Fin m → E, ‖coefficientRgSourceTaylorReadout (f u) e‖) * (R : ℝ) ^ m
  let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let W := Equiv.Perm (Fin d.external)
  let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let reorder : (H × W × Z) ≃ SourceRGOutgoingWickIndex d :=
    { toFun := fun t => (t.2.1, t.2.2, t.1)
      invFun := fun u => (u.2.2, u.1, u.2.1)
      left_inv := by rintro ⟨h, π, z⟩; rfl
      right_inv := by rintro ⟨π, z, h⟩; rfl }
  have hB (m) : Summable (B m) :=
    (summable_sum fun (e : Fin m → E) _ => hRows m e).mul_right _
  have hOrdered (m) (e : Fin m → E) :
      (∑ h : H, ∑ π : W, ∑' z : Z, ‖coefficientRgSourceTaylorReadout (f (π, z, h)) e‖) =
        ∑' u, ‖coefficientRgSourceTaylorReadout (f u) e‖ := by
    let b (u : SourceRGOutgoingWickIndex d) := ‖coefficientRgSourceTaylorReadout (f u) e‖
    change _ = ∑' u, b u
    rw [← reorder.tsum_eq b]
    have h : Summable (b ∘ reorder) := reorder.summable_iff.mpr (hRows m e)
    change _ = ∑' u, (b ∘ reorder) u
    rw [h.tsum_prod, tsum_fintype]
    apply Finset.sum_congr rfl
    intro t _
    rw [(h.prod_factor t).tsum_prod, tsum_fintype]
    rfl
  have hEq (m) : M m = C * ∑' u, B m u := by
    let b (u : SourceRGOutgoingWickIndex d) (e : Fin m → E) :=
      ‖coefficientRgSourceTaylorReadout (f u) e‖
    have hT : (∑' u, ∑ e, b u e) = ∑ e, ∑' u, b u e :=
      Summable.tsum_finsetSum (fun e _ => hRows m e)
    have hOrdered' :
        (∑ e : Fin m → E, ∑ h : H, ∑ π : W, ∑' z : Z, b (π, z, h) e) =
          ∑' u, ∑ e, b u e :=
      (Finset.sum_congr rfl (fun e _ => hOrdered m e)).trans hT.symm
    have hEq' := congrArg (fun v : ℝ => C * (v * (R : ℝ) ^ m)) hOrdered'
    change M m = C * (∑' u, (∑ e, b u e) * (R : ℝ) ^ m)
    rw [tsum_mul_right]
    exact hEq'
  have hM : Summable (fun m => ∑' u, B m u) := by
    have h := hMass.mul_left C⁻¹
    change Summable (fun m => C⁻¹ * M m) at h
    simpa only [hEq, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using h
  have hSum : Summable fun u : SourceRGOutgoingWickIndex d × ℕ => B u.2 u.1 :=
    ((summable_prod_of_nonneg (fun u : ℕ × SourceRGOutgoingWickIndex d =>
      show 0 ≤ B u.1 u.2 from by dsimp only [B]; positivity)).mpr ⟨hB, hM⟩).prod_symm
  obtain ⟨P, hP, hBound⟩ :=
    sourceRGRawColorContraction_hasPowerSeries_of_wickRows G d (fun t _ => input t) α x hR hf hSum
  refine ⟨P, hP, ?_, ?_⟩
  · intro m
    change C * (‖P m‖ * (R : ℝ) ^ m) ≤ M m
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (hBound m) hC.le
  · exact sourceRGRawColorContraction_taylorReadout_eq_wickSum_of_weightedBasis
      G d (fun t _ => input t) α x hR hf hSum

/-- The weighted color contraction evaluated on a requested word has
a Taylor series. Datums with a different retained degree contribute
zero, and on the matching sector the output weight is independent
of the datum. This version includes the step's arity factorial. -/
theorem sourceRGRawColorContraction_hasPowerSeries_atWord_of_wickBasisMass
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0)
    {R : NNReal} (hR : 0 < R)
    (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ)
    (hWord : ∀ h : d.external = n, a = α ∘ Fin.cast h ∧ y = x ∘ Fin.cast h) :
    let f (u : SourceRGOutgoingWickIndex d) (A : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm G d (fun _ => input A) a y u
    (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 (R : ℝ))) →
    (∀ m (e : Fin m → E), Summable fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) →
    Summable (sourceRGOutgoingWickBasisMass G d input a y ρ s ζ R) →
    ∃ P : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall (fun A => ((r + 1).factorial : ℂ)⁻¹ *
        sourceRGRawColorContraction G (r + 1) d (fun _ => input A) n α x) P 0 R ∧
      ∀ m, (ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
          ‖ζ⁻¹ ^ (n / 2)‖ * (s ^ jetWordOrder α / (n.factorial : ℝ))) *
          (‖P m‖ * (R : ℝ) ^ m) ≤
        sourceRGOutgoingWickBasisMass G d input a y ρ s ζ R m := by
  intro f hf hRows hSum
  by_cases hd : d.external = n
  · subst n
    have ha : a = α := by simpa using (hWord rfl).1
    have hy : y = x := by simpa using (hWord rfl).2
    subst a
    subst y
    obtain ⟨P, hP, hBound, _⟩ := sourceRGRawColorContraction_hasPowerSeries_of_wickBasisMass G d
      input α x hρ hs hζ hR hf hRows hSum
    let c := ((r + 1).factorial : ℂ)⁻¹
    refine ⟨c • P, ?_, ?_⟩
    · refine (hP.const_smul (c := c)).congr fun t _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
    · intro m
      refine le_trans (le_of_eq ?_) (hBound m)
      rw [FormalMultilinearSeries.smul_apply, norm_smul]
      dsimp only [c]
      ring
  · let P := constFormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) (0 : ℂ)
    have hP : HasFPowerSeriesOnBall (fun _ : CoefficientRgFiniteSource E => (0 : ℂ)) P 0 R :=
      (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (e := (0 : CoefficientRgFiniteSource E))
        (c := (0 : ℂ))).mono (by exact_mod_cast hR : (0 : ℝ≥0∞) < R) le_top
    refine ⟨P, hP.congr (fun A _ => ?_), fun m => ?_⟩
    · have hn : n ≠ d.external := fun h => hd h.symm
      change 0 = ((r + 1).factorial : ℂ)⁻¹ *
        sourceRGRawSector (n := d.external)
          (jetKernelOneStepAlternatingContraction d.family G.value
            (sourceRGRawMaskedInput d.family d.mask (fun _ => input A))) n α x
      rw [sourceRGRawSector, dite_eq_right hn, mul_zero]
    · have hp : P = 0 := by simp [P]
      rw [hp]
      simp only [FormalMultilinearSeries.zero_apply, norm_zero, zero_mul, mul_zero]
      unfold sourceRGOutgoingWickBasisMass
      positivity

end TiltedIsing.Impl.RG

end
