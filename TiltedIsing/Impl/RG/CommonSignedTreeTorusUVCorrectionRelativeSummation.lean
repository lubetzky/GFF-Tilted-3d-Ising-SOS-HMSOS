-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRelativeCount
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSelf
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import TiltedIsing.Impl.RG.JetKernelOneStepSelectedHistoryCount
import Mathlib.Tactic

/-! # Summing the cutoff correction on a common radius -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The finite retained profile mass of the actual corrected input.
It uses the output scale for its engineering weight and the incoming
scale for the spatial and jet weights inside the nonnegative sum. -/
@[expose] noncomputable def physicalUVCorrectionRetainedMass
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ ρ : ℝ) {r m : ℕ} (degree retained : Fin (r+1) → ℕ) (typ : Fin m → Fin 3) : ℝ :=
  let s := infraredScale O.shell 0
  let n := ∑ i, retained i
  let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
  let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
    jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
  (ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
    ‖((r+1).factorial : ℂ)⁻¹‖ * ((s ^ 2)^r)⁻¹) *
    ∑ owner : Fin m → Fin (r+1),
      let nsrc (i : Fin (r+1)) := Fintype.card {j : Fin m // owner j = i}
      let labels (i : Fin (r+1)) := (Fintype.equivFin {j : Fin m // owner j = i}).symm
      ((∏ i, ((nsrc i).factorial : ℝ)) / (m.factorial : ℝ)) *
        ∑ S : I, ∑ b : JetKernelOneStepColorFiber degree retained S,
          let d := datum S b
          ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex, ∑' v,
            physicalUVCorrectionColorRow O V w κ d ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
              owner typ nsrc labels h v

private theorem physicalUVCorrectionRetainedMass_nonneg
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    {κ ρ : ℝ} (hρ : 0 ≤ ρ) {r m : ℕ} (degree retained : Fin (r+1) → ℕ)
    (typ : Fin m → Fin 3) :
    0 ≤ physicalUVCorrectionRetainedMass O V w κ ρ degree retained typ := by
  have hs : 0 < infraredScale O.shell 0 := div_pos O.shell.dStar.property (by positivity)
  unfold physicalUVCorrectionRetainedMass physicalUVCorrectionColorRow
  positivity

/-- The engineering bound holds on the whole retained box, including
profiles with no compatible connected contraction. -/
theorem physicalUVCorrectionRetainedMass_le_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    {r m : ℕ} (degree : Fin (r+1) → ℕ)
    (retained : {e // e ∈ jetKernelOneStepRetainedBox degree}) (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let A (d l : ℕ) := (s^2)⁻¹ * ρ ^ (d+2) * (Real.sqrt s) ^ (d+2) *
      (if l = 0 then (V.degreeNorm κ s d).toReal
        else sourceRGInitialMarkedChildBudget c ρm B (d+2) l / ((d+2).factorial : ℝ))
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    physicalUVCorrectionRetainedMass O V w κ ρ degree retained.val typ ≤
      (4 * (Cint / Cgram) ^ r / ((r+1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
        (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ retained.val i *
          τ ^ (degree i + 2 - retained.val i)) *
        ∑ profile ∈ (Finset.univ : Finset (Fin (r+1))).piAntidiag m, ∏ i, A (degree i) (profile i) := by
  intro s w A a τ
  let I := JetKernelOneStepSelections (fun i => degree i + 2) retained.val
  let datum (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) :=
    jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained.val S b
  have hs : 0 < s := G.scale_pos
  have hInt : 0 < Cint := G.line_pos
  have hGram : 0 < Cgram := G.gram_pos
  by_cases h : ∃ (S : I) (b : JetKernelOneStepColorFiber degree retained.val S),
      Nonempty (JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex)
  · obtain ⟨S, b, ⟨history⟩⟩ := h
    let d := datum S b
    let q := d.pairs
    let k := d.external / 2
    have hk : 2 * k = d.external := by
      obtain ⟨l, hl⟩ := d.external_even
      dsimp only [k]
      omega
    have hret : (∑ i, retained.val i) = 2 * k := by rw [hk, d.external_eq]; rfl
    have htot : (∑ i, (degree i + 2)) = 2*q + 2*k := by
      have htotal := d.total_degree
      change (∑ i, (degree i + 2)) = q + q + d.external at htotal
      omega
    have hle (i) : retained.val i ≤ degree i + 2 :=
      Nat.le_of_lt_succ (Finset.mem_range.mp ((Fintype.mem_piFinset.mp retained.property) i))
    have hbound := physicalUVCorrection_colorRows_halfScale_mass_le_of_outerBudgets
      Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU
      degree retained.val typ htot hret hle (wickHistory_arity_le_pairs d history)
      (fun owner i => (Fintype.equivFin {j : Fin m // owner j = i}).symm)
    dsimp only at hbound
    unfold physicalUVCorrectionRetainedMass
    dsimp only
    rw [hret]
    simpa only [inv_one, one_pow, norm_one, mul_one, Real.norm_eq_abs, abs_one] using hbound
  · push Not at h
    have hz : physicalUVCorrectionRetainedMass O V w κ ρ degree retained.val typ = 0 := by
      unfold physicalUVCorrectionRetainedMass
      dsimp only
      rw [mul_eq_zero]
      right
      apply Finset.sum_eq_zero
      intro owner _
      rw [mul_eq_zero]
      right
      apply Finset.sum_eq_zero
      intro S _
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro t _
      exact ((h S b).false t).elim
    rw [hz]
    apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => by dsimp only [a, τ]; positivity))
    apply Finset.sum_nonneg
    intro profile _
    apply Finset.prod_nonneg
    intro i _
    unfold A
    apply mul_nonneg (by positivity)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · unfold sourceRGInitialMarkedChildBudget
      exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- The actual branching correction has a joint connected-order,
degree and source-order envelope on the radius chosen from its
ordinary mass and marked budget. The radius is common for all
choices of source types at each order. -/
theorem physicalUVCorrection_branchingMass_summable_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    ratio * (V.normAt κ ρ s).toReal ≤ 1 / 4 →
    ∃ R : ℝ, 0 < R ∧ R ≤ ρm ∧ ∀ typ : (m : ℕ) → Fin m → Fin 3,
      Summable (fun u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ =>
        (∑ e ∈ jetKernelOneStepRetainedBox u.2.1,
          physicalUVCorrectionRetainedMass O V w κ ρ u.2.1 e (typ u.2.2)) * R ^ u.2.2) := by
  intro s w a τ ratio ha hbranch hDegree hsmall
  have hs : 0 < s := G.scale_pos
  have hInt : 0 < Cint := G.line_pos
  have hGram : 0 < Cgram := G.gram_pos
  have hratio : 0 ≤ ratio := div_nonneg hInt.le hGram.le
  obtain ⟨R, hR, hRρ, hRmass⟩ := sourceRGInitialOutgoingCountedMajorants_of_budgets (κ := κ)
    hρ hs c ρm hρm Bmax hBmax 1 hDegree hratio
  obtain ⟨_, hMass⟩ := hRmass (a := a) (τ := τ) (by unfold a; positivity)
    (by unfold τ; positivity) ha hbranch V B hmax hU hsmall
  refine ⟨R,hR,hRρ,fun typ => ?_⟩
  let A (d l : ℕ) := (s^2)⁻¹ * ρ ^ (d+2) * (Real.sqrt s) ^ (d+2) *
    (if l = 0 then (V.degreeNorm κ s d).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (d+2) l / ((d+2).factorial : ℝ))
  let mass (u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ) :=
    (∑ e ∈ jetKernelOneStepRetainedBox u.2.1,
      physicalUVCorrectionRetainedMass O V w κ ρ u.2.1 e (typ u.2.2)) * R ^ u.2.2
  apply (show Summable (fun u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ =>
    jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ ratio *
      ∑ p ∈ (Finset.univ : Finset (Fin (u.1+2))).piAntidiag u.2.2,
        ∏ i, (A (u.2.1 i) (p i) * R ^ (p i))) from by simpa only [A, Nat.cast_one, one_mul] using hMass)
    |>.of_nonneg_of_le (g := mass)
  · rintro ⟨r, d, m⟩
    exact mul_nonneg (Finset.sum_nonneg fun e _ =>
      physicalUVCorrectionRetainedMass_nonneg O V w hρ.le d e (typ m)) (pow_nonneg hR.le m)
  · rintro ⟨r, d, m⟩
    let box := jetKernelOneStepRetainedBox d
    let C₀ := 4 * ratio ^ (r+1) / ((r+2).factorial : ℝ)
    let C (e : Fin (r+2) → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
        ∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)
    let P := ∑ profile ∈ (Finset.univ : Finset (Fin (r+2))).piAntidiag m, ∏ i, A (d i) (profile i)
    have hbound : (∑ e ∈ box, physicalUVCorrectionRetainedMass O V w κ ρ d e (typ m)) ≤
        ∑ e ∈ box, (C₀ * C e) * P := by
      apply Finset.sum_le_sum
      intro e he
      have hb := physicalUVCorrectionRetainedMass_le_of_outerBudgets
        Q Kf L M sites y O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d ⟨e,he⟩ (typ m)
      dsimp only [C₀, C, P]
      exact hb.trans_eq (by ring)
    have hP :
        ∑ profile ∈ (Finset.univ : Finset (Fin (r+2))).piAntidiag m,
          ∏ i, (A (d i) (profile i) * R ^ (profile i)) = P * R ^ m := by
      unfold P
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro profile hp
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hp).1]
    refine (mul_le_mul_of_nonneg_right hbound (pow_nonneg hR.le m)).trans_eq ?_
    rw [hP]
    unfold jetKernelOneStepCountedBranching
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change (C₀ * (∑ e ∈ box, C e) * P) * R ^ m =
      C₀ * (∑ e ∈ box, C e) * (P * R ^ m)
    ring

/-- The contracted unary correction is also summable in complete
field degree and source order. The retained profile leaves at least
two occurrences for the self-contraction. The no-contraction carry
has its separate marked budget. -/
theorem physicalUVCorrection_unaryMass_summable_of_outerBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax) :
    let s := infraredScale O.shell 0
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    2 * ρ * Real.sqrt s / min 1 c.val < 1 →
    ratio * (V.normAt κ ρ s).toReal ≤ 1 / 4 →
    ∃ R : ℝ, 0 < R ∧ R ≤ ρm ∧ ∀ typ : (m : ℕ) → Fin m → Fin 3,
      Summable (fun u : ℕ × ℕ =>
        (∑ k ∈ Finset.range (u.1 + 1), physicalUVCorrectionRetainedMass O V w κ ρ
          (fun _ : Fin 1 => u.1) (fun _ => u.1 - k) (typ u.2)) * R ^ u.2) := by
  intro s w a τ ratio ha hbranch hDegree hsmall
  have hs : 0 < s := G.scale_pos
  have hInt : 0 < Cint := G.line_pos
  have hGram : 0 < Cgram := G.gram_pos
  obtain ⟨R, hR, hRρ, hRmass⟩ := sourceRGInitialOutgoingCountedMajorants_of_budgets (κ := κ)
    hρ hs c ρm hρm Bmax hBmax 1 hDegree (div_nonneg hInt.le hGram.le)
  obtain ⟨hMass, _⟩ := hRmass (a := a) (τ := τ) (by unfold a; positivity)
    (by unfold τ; positivity) ha hbranch V B hmax hU hsmall
  refine ⟨R,hR,hRρ,fun typ => ?_⟩
  let A (d l : ℕ) := (s^2)⁻¹ * ρ ^ (d+2) * (Real.sqrt s) ^ (d+2) *
    (if l = 0 then (V.degreeNorm κ s d).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (d+2) l / ((d+2).factorial : ℝ))
  have hMajor : Summable (fun u : ℕ × ℕ =>
      jetKernelOneStepCountedSelf u.1 a τ * (A u.1 u.2 * R^u.2)) := by
    simpa only [A, Nat.cast_one, one_mul] using hMass
  apply hMajor.of_nonneg_of_le
  · rintro ⟨f, m⟩
    exact mul_nonneg (Finset.sum_nonneg fun k _ =>
      physicalUVCorrectionRetainedMass_nonneg O V w hρ.le (fun _ : Fin 1 => f)
        (fun _ => f - k) (typ m)) (pow_nonneg hR.le m)
  · rintro ⟨f, m⟩
    have hA : 0 ≤ A f m := by
      dsimp only [A]
      apply mul_nonneg (by positivity)
      split_ifs
      · exact ENNReal.toReal_nonneg
      · unfold sourceRGInitialMarkedChildBudget
        exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hbound (k : ℕ) (hk : k ∈ Finset.range (f+1)) :
        physicalUVCorrectionRetainedMass O V w κ ρ (fun _ : Fin 1 => f) (fun _ => f - k) (typ m) ≤
          4 * (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) * A f m := by
      let d : Fin 1 → ℕ := fun _ => f
      let e : {e // e ∈ jetKernelOneStepRetainedBox d} := ⟨fun _ => f - k, by
        apply Fintype.mem_piFinset.mpr
        intro i
        exact Finset.mem_range.mpr (show f - k < f + 2 + 1 by omega)⟩
      have hk' : k ≤ f := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have he : f + 2 - (f - k) = k + 2 := by omega
      have hchoose : (f + 2).choose (f - k) = (f + 2).choose (k + 2) := by
        rw [← he]
        exact (Nat.choose_symm (by omega)).symm
      let T := (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => k+2)) : ℝ)
      have hT : T ≤ 1 := by
        dsimp only [T]
        exact_mod_cast jetKernelOneStep_single_assignment_count (fun _ : Fin 1 => k+2)
      have h := physicalUVCorrectionRetainedMass_le_of_outerBudgets Q Kf L M sites y
        O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d e (typ m)
      have hh : physicalUVCorrectionRetainedMass O V w κ ρ d e.val (typ m) ≤
          4 * T * (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) * A f m := by
        change _ ≤ (4 * ratio^(0 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f + 2 - (f - k))) : ℝ) *
          (∏ _ : Fin 1, ((f+2).choose (f-k) : ℝ) * a ^ (f-k) * τ ^ (f+2-(f-k))) *
          ∑ v ∈ (Finset.univ : Finset (Fin 1)).piAntidiag m, ∏ i : Fin 1, A f (v i) at h
        simpa only [T, he, hchoose, piAntidiag_fin_one, Finset.sum_singleton,
          Fin.prod_univ_one, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one] using h
      refine hh.trans ?_
      have hF : 0 ≤ (((f+2).choose (k+2) : ℝ) * a^(f-k) * τ^(k+2)) := by
        dsimp only [a, τ]
        positivity
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 4)) hF)
        hA).trans_eq (by rw [mul_one])
    refine (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun k hk => hbound k hk) (pow_nonneg hR.le m)).trans_eq ?_
    unfold jetKernelOneStepCountedSelf
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

