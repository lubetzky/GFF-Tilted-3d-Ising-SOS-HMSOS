-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickAllocation
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSlice
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingAllocationOrder
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import TiltedIsing.Impl.RG.JetKernelExteriorMass
import Mathlib.Tactic

/-! # Absolute Taylor coefficients at a retained field word -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- For one retained-word permutation, the Wick
Taylor coefficient is summable over its actual internal positions.
The bound keeps the allocation average and the retained derivative
power, so it can be summed against the counted color budgets. -/
theorem sourceRGOutgoingWickTerm_taylorMass_le_of_sampledBudgets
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
    (A : ℕ → ℕ → ℝ) {m r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (pin : Fin d.external) (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (π : Equiv.Perm (Fin d.external))
    (order : ∀ (owner : Fin m → Fin (r + 1)) i,
      Fin (Fintype.card {l : Fin m // owner l = i}) ≃ {l : Fin m // owner l = i}) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let s := infraredScale D.shell j
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun A' : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A' n a u) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ A m →
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let f (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :=
      ‖coefficientRgSourceTaylorReadout
        (fun t => sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
          (fun _ => sourceRGRawAdd U (δ t)) α x (π, z, h)) e‖
    Summable f ∧
      ((s ^ 2) ^ r * s ^ jetWordOrder α) * ∑' z, f z ≤
        ∑ owner : Fin m → Fin (r + 1),
          ((∏ i, ((Fintype.card {l : Fin m // owner l = i}).factorial : ℝ)) / (m.factorial : ℝ)) *
            ∑' v, sourceRGOutgoingColorRow D g H V w j κ d pin owner (fun l => (e l).val.2)
              (fun i => Fintype.card {l : Fin m // owner l = i}) (order owner) h v := by
  classical
  intro w s hAnalytic hA δ U f
  obtain ⟨labels, hAlloc⟩ := sourceRGOutgoingWickTerm_taylorReadout_eq_allocations_of_analytic
    D g H V w j e d (hAnalytic E) h
  let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let count (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    Fintype.card {l : Fin m // owner l = i}
  let ec (l : Fin m) := (e l).val
  let alloc (owner : Fin m → Fin (r + 1)) :=
    (∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)
  let R (owner : Fin m → Fin (r + 1)) :=
    sourceRGOutgoingColorRow D g H V w j κ d pin owner (fun l => (ec l).2)
      (count owner) (labels owner) h
  let ext (z : I) := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
  let cov (z : I) := jetKernelOneStepCovariance (sourceRGPairing D g j).value z
  let K (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1))
      (a : Fin (d.family.words i).length → JetLeg) (u : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedRunningChild D g H V w j (d.mask i) a u (fun l => ec (labels owner i l).val)
  let W (owner : Fin m → Fin (r + 1)) (z : I) :=
    ‖jetKernelOneStepDatumNormalization d.family *
      (jetKernelOneStepInputProduct d.family (K owner) (ext z) *
        renormalizedVertexBBFChannel d.family (cov z) h.1.val h.2.val)‖
  let T := (s ^ 2) ^ r * s ^ jetWordOrder α
  have hT : 0 < T := by
    have := G.scale_pos
    dsimp only [T]
    positivity
  have hs (owner : Fin m → Fin (r + 1)) :
      Summable (W owner) ∧ (T / (d.external.factorial : ℝ)) * ∑' z, W owner z ≤ ∑' v, R owner v := by
    have hR : Summable (R owner) := (sourceRGOutgoingColorRow_histories_le_of_sampledBudgets
      Q Kf L M sites y D g H V j hρ G hpoint hU A d pin owner (fun l => (ec l).2)
      (count owner) (labels owner) hAnalytic hA).1 h
    have hSlice := sourceRGOutgoingColorRow_slice_le_of_summable Q Kf L M sites y D g H V j
      G.kappa_nonneg d pin h owner (count owner) (labels owner) (α ∘ π) (x ∘ π) ec hAnalytic hR
    simpa only [T, jetWordOrder_comp] using hSlice
  have halloc (owner : Fin m → Fin (r + 1)) : 0 ≤ alloc owner := by
    dsimp only [alloc]
    positivity
  let major (z : I) := ∑ owner, alloc owner * ((T / (d.external.factorial : ℝ)) * W owner z)
  have hMajor : Summable major := summable_sum fun owner _ =>
    (((hs owner).1.mul_left _).mul_left _)
  have hle (z : I) : T * f z ≤ major z := by
    let b := jetKernelOneStepDatumNormalization d.family *
      renormalizedVertexBBFChannel d.family (cov z) h.1.val h.2.val
    let P (owner : Fin m → Fin (r + 1)) :=
      ∏ i, ((count owner i).factorial : ℂ) * K owner i
        (fun l => (ext z ((d.family.words i).get l)).1)
        (fun l => (ext z ((d.family.words i).get l)).2)
    let a := (d.external.factorial : ℝ)⁻¹
    let c := (m.factorial : ℝ)⁻¹
    change T * ‖coefficientRgSourceTaylorReadout _ e‖ ≤ _
    rw [hAlloc α x π z]
    change T * ‖((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
      ((m.factorial : ℂ)⁻¹ * b * ∑ owner, P owner)‖ ≤ _
    simp only [norm_mul, norm_inv, Complex.norm_natCast, firstTree_unitSign_norm, mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ c * ‖b‖))
      (by positivity : 0 ≤ a)) hT.le).trans_eq ?_
    dsimp only [major]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    simp only [P, W, norm_prod, norm_mul, Complex.norm_natCast, Finset.prod_mul_distrib,
      jetKernelOneStepInputProduct, alloc, b, a, c, div_eq_mul_inv]
    ring
  have hsum := hMajor.of_nonneg_of_le (fun z => mul_nonneg hT.le (norm_nonneg _)) hle
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] using hsum.mul_left T⁻¹
  · have hOrder (owner : Fin m → Fin (r + 1)) :
        sourceRGOutgoingColorRow D g H V w j κ d pin owner (fun l => (ec l).2)
          (count owner) (order owner) h = R owner :=
      sourceRGOutgoingColorRow_labels_eq_of_analytic D g H V w j κ d pin owner (fun l => (ec l).2)
        (count owner) (order owner) (labels owner) h hAnalytic
    change T * ∑' z, f z ≤ ∑ owner, alloc owner *
      ∑' v, sourceRGOutgoingColorRow D g H V w j κ d pin owner (fun l => (ec l).2)
        (count owner) (order owner) h v
    simp_rw [hOrder]
    rw [← tsum_mul_left]
    refine (hsum.tsum_le_tsum hle hMajor).trans ?_
    rw [Summable.tsum_finsetSum (fun owner _ => ((hs owner).1.mul_left _).mul_left _)]
    apply Finset.sum_le_sum
    intro owner _
    rw [tsum_mul_left, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hs owner).2 (halloc owner)

/-- The marked norm of the selected moving first step gives absolute
summability of the signed initial outgoing Wick coefficients at every
Taylor order and fixed datum, on each finite support. -/
theorem sourceRGOutgoingWickTerm_zero_taylorMass_summable_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (hscale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a.val)
    (hs₁ : infraredScale D.shell 0 ≤ 1) {m r : ℕ}
    {E : Finset CoefficientRgEdge} (e : Fin m → E) (d : JetKernelOneStepColorDatum (r + 1))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    firstBulkSourceMarkedNorm w a c σ < ⊤ →
    let U := (sourceRGSourceFreeInput D g H V 0).value
    Summable fun u : SourceRGOutgoingWickIndex d =>
      ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm (sourceRGPairing D g 0) d
        (fun _ => sourceRGRawAdd U (coefficientRgFirstStepSourceField w D.shell.p t)) α x u) e‖ := by
  classical
  intro w hw U
  let B := firstBulkSourceMarkedNorm w a c σ
  let A (f m : ℕ) := sourceRGInitialMarkedChildBudget c σ B f m / (f.factorial : ℝ)
  have hA : SourceRGRunningMarkedChildMassBound D g H V w 0 κ A :=
    sourceRGRunningMarkedChildMassBound_zero_of_markedNorm Q Kf L M sites y D g H V
      a c σ hσ G.kappa_nonneg hscale hs₁ hw
  have hAn (E' : Finset CoefficientRgEdge) n u v :
      AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) 0 t n u v) 0 :=
    coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c σ hσ hw D.shell.p E' n u v
  let pin : Fin d.external :=
    ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
  let order (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    (Fintype.equivFin {l : Fin m // owner l = i}).symm
  let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let T := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let f (u : SourceRGOutgoingWickIndex d) :=
    ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm (sourceRGPairing D g 0) d
      (fun _ => sourceRGRawAdd U (coefficientRgFirstStepSourceField w D.shell.p t)) α x u) e‖
  have hf (π : Equiv.Perm (Fin d.external)) (h : T) : Summable (fun z : I => f (π, z, h)) :=
    (sourceRGOutgoingWickTerm_taylorMass_le_of_sampledBudgets Q Kf L M sites y D g H V 0
      hρ G hpoint hU A e d h pin α x π order hAn (fun l _ f => hA f l)).1
  apply (summable_prod_of_nonneg (fun u : SourceRGOutgoingWickIndex d => norm_nonneg _)).mpr
  refine ⟨?_, Summable.of_finite⟩
  intro π
  apply (Equiv.prodComm T I).summable_iff.mp
  apply (summable_prod_of_nonneg (fun u : T × I => (show 0 ≤ f (π, u.2, u.1) from norm_nonneg _))).mpr
  exact ⟨hf π, Summable.of_finite⟩

end TiltedIsing.Impl.RG

end
