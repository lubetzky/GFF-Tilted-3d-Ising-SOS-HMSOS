-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkIncoming
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkOrdinary
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCount
import Mathlib.Tactic

/-! # Spatial Wick row summability at a fixed physical tuple -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The fixed-tuple child budget gives the positive-order rows needed by
the sampled coefficient step. Their entire outgoing field word is
summed while the physical source coordinates stay fixed. -/
theorem sourceRGOutgoingFixedMarkWickRows_summable_of_fixedMarkBudget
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
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {E : Finset CoefficientRgEdge} :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let input (t : CoefficientRgFiniteSource E) :=
      sourceRGRawAdd (sourceRGSourceFreeInput D g H V j).value (δ t)
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    ∀ {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (_ : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (π : Equiv.Perm (Fin d.external)),
      Summable fun u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin d.external → JetLeg × (ℤ × ℤ)) =>
        let a := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm (sourceRGPairing D g j) d (fun _ => input t) a x (π, u.1, h)) e‖ := by
  intro s w δ input hAnalytic hB r m d hm e h π
  let root : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  obtain ⟨labels, hWick⟩ := sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_fixedRows
    D g H V w j κ e d π h (hAnalytic E)
  let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    Fintype.card {k : Fin m // o k = i}
  have hRows (o : Fin m → Fin (r + 1)) :
      Summable (sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o (Subtype.val ∘ e)
        (count o) (labels o) h) :=
    (sourceRGOutgoingFixedMarkColorRow_histories_le_of_fixedMarkBudget Q Kf L M sites y
      D g H V j hρ hCpoint G hpoint hU B d o root (Subtype.val ∘ e)
      (count o) (labels o) hAnalytic hB).1 h
  let I := (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
    (Fin d.external → JetLeg × (ℤ × ℤ))
  let weight (u : I) := s ^ jetWordOrder (fun k => (u.2 k).1) *
    sourceRGFixedMarkOutgoingWeight κ s (fun k => (u.2 k).2) (Subtype.val ∘ e)
  let coefficient (u : I) := ‖coefficientRgSourceTaylorReadout (fun t =>
    sourceRGOutgoingWickTerm (sourceRGPairing D g j) d (fun _ => input t)
      (fun k => (u.2 k).1) (fun k => (u.2 k).2) (π, u.1, h)) e‖
  change Summable (fun u => weight u * coefficient u)
  have hs : 0 < s := G.scale_pos
  let factor := (s ^ 2) ^ r
  have hFactor : factor ≠ 0 := by unfold factor; positivity
  have hSum := (hWick hRows).1
  change Summable (fun u : I =>
    factor * s ^ jetWordOrder (fun k => (u.2 k).1) *
      sourceRGFixedMarkOutgoingWeight κ s (fun k => (u.2 k).2) (Subtype.val ∘ e) *
      coefficient u) at hSum
  have hEq (u : I) : factor * s ^ jetWordOrder (fun k => (u.2 k).1) *
      sourceRGFixedMarkOutgoingWeight κ s (fun k => (u.2 k).2) (Subtype.val ∘ e) *
      coefficient u = factor * (weight u * coefficient u) := by unfold weight; ring
  simp_rw [hEq] at hSum
  exact (summable_mul_left_iff hFactor).mp hSum

end TiltedIsing.Impl.RG

end
