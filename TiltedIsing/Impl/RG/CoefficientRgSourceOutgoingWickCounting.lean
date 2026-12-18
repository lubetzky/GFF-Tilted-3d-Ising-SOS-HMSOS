-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickMass
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # From the signed outgoing Taylor rows to their counted majorant -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The signed Wick Taylor rows at fixed incoming degrees and retained
counts have the positive majorant of the outgoing allocation theorem.
The sum over retained permutations cancels its averaging factorial
before the color and Wick sums. This keeps the exact incoming jet
powers needed for the half-scale estimate (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingWickTerms_selection_sum_le_of_sampledBudgets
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
    (degree retained : Fin (r + 1) → ℕ) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E' : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n a u) 0) →
    SourceRGRunningMarkedChildMassBoundThrough D g H V w j κ A m →
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    ∀ (α : ∀ S b, Fin (datum S b).external → JetLeg)
      (x : ∀ S b, Fin (datum S b).external → ℤ × ℤ),
    let count (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      Fintype.card {l : Fin m // owner l = i}
    let order (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin m // owner l = i}).symm
    let weight (owner : Fin m → Fin (r + 1)) :=
      (∏ i, ((count owner i).factorial : ℝ)) / (m.factorial : ℝ)
    let row (owner : Fin m → Fin (r + 1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
      sourceRGOutgoingColorRow D g H V w j κ (datum S b)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum S b).nonconstant⟩ owner
        (fun l => (e l).val.2) (count owner) (order owner) h
    (∑ S, ∑ b, ∑ h : JetKernelOneStepWickHistories
          (datum S b).family.blackVertex (datum S b).family.whiteVertex,
        ((s ^ 2) ^ r * s ^ jetWordOrder (α S b) / ((datum S b).external.factorial : ℝ)) *
          ∑ π : Equiv.Perm (Fin (datum S b).external), ∑' z,
            ‖coefficientRgSourceTaylorReadout (fun t =>
              sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
                (fun _ => sourceRGRawAdd U (δ t)) (α S b) (x S b) (π, z, h)) e‖) ≤
      ∑ owner, weight owner * ∑ S, ∑ b, ∑ h, ∑' v, row owner S b h v := by
  classical
  intro s w hAnalytic hA δ U I datum α x count order weight row
  let bound (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
    ∑ owner, weight owner * ∑' v, row owner S b h v
  have ha (S b h) :
      ((s ^ 2) ^ r * s ^ jetWordOrder (α S b) / ((datum S b).external.factorial : ℝ)) *
        (∑ π : Equiv.Perm (Fin (datum S b).external), ∑' z,
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
              (fun _ => sourceRGRawAdd U (δ t)) (α S b) (x S b) (π, z, h)) e‖) ≤ bound S b h := by
    let d := datum S b
    let fac : ℝ := d.external.factorial
    have hfac : 0 < fac := by dsimp only [fac]; positivity
    have hM (π : Equiv.Perm (Fin d.external)) :=
      (sourceRGOutgoingWickTerm_taylorMass_le_of_sampledBudgets Q Kf L M sites y D g H V j
        hρ G hpoint hU A e d h ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
        (α S b) (x S b) π order hAnalytic hA).2
    let F (π : Equiv.Perm (Fin d.external)) :=
      ∑' z, ‖coefficientRgSourceTaylorReadout (fun t =>
        sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
          (fun _ => sourceRGRawAdd U (δ t)) (α S b) (x S b) (π, z, h)) e‖
    let C := (s ^ 2) ^ r * s ^ jetWordOrder (α S b)
    change (C / fac) * (∑ π, F π) ≤ bound S b h
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hfac).mpr
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun π _ => hM π).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, fac]
    ring
  refine (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun h _ =>
    ha S b h).trans_eq ?_
  dsimp only [bound]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ S, ∑ b, ∑ owner, ∑ h, weight owner * ∑' v, row owner S b h v :=
      Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ S, ∑ owner, ∑ b, ∑ h, weight owner * ∑' v, row owner S b h v :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end TiltedIsing.Impl.RG

end
