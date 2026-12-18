-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryPhysicalMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGramControl
import Mathlib.Tactic

/-! # Sampled mass of the one-retained color sector -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The adapted sampling kernel controls the one-retained sector with the
same rescaled masked child product as the contracted mass. The marked
child pays the displacement and the sampling constants are fixed before
the scale and Wick datum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedDatum_rescaledSampleMass_of_rows (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ cΓ b : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
      let s := infraredScale D.shell j
      ∀ (S : JetKernelTreeShellControl g κ s c₁ cΓ) {R : ℝ},
        0 < b → κ ≤ κ₀ → 0 ≤ R → S.HasDisplacementBound R →
        ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
        (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
        (contracted : Fin (d.pairs + d.pairs + d.external)) (slot : Fin d.external),
        d.family.owner contracted = root →
        d.family.owner (sourceRetainedBlock d.pairs d.external slot) = root →
        ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ),
        CoefficientRgCenteredColorInputs d root pivot κ s b U N →
        let a := d.family
        let q := d.pairs
        let n := d.external
        let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let g' := sourceRGRescaledPairing g s
        let K := sourceRGRawMaskedInput a d.mask U
        let K' (v : Fin (r + 1)) (α : Fin (a.words v).length → JetLeg)
            (x : Fin (a.words v).length → ℤ × ℤ) :=
          (s : ℂ) ^ jetWordOrder α * K v α x
        let cutoff (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let mass (u : (Z × (ℤ × ℤ)) × H) :=
          let sample := sourceRGRetainedHistorySample g' a u.2 cutoff κ s u.1.1 contracted slot 0 u.1.2
          (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K' u.1.1‖
        let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {f : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex f = v}))
        let bound := count * ((cΓ * s) ^ (q - r) * (C * (2 / b ^ 2) *
          (∏ v ∈ Finset.univ.erase root, N v) * (c₁ * s) ^ r))
        Summable mass ∧ (∑' u, mass u) ≤ bound * N root := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsample⟩ := sourceRGRetainedHistories_physicalSampleMass_of_rows D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ cΓ b g s S R hb hκ hR hD r d root pivot contracted slot hcontracted hslot U N hInputs
    a q n Z H g' K K' cutoff mass count bound
  let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
    (y (pivot v)).2 = 0}
  have hK (v : Fin (r + 1)) (hv : v ≠ root) (α : Fin (a.words v).length → JetLeg)
      (x : Fin (a.words v).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖K' v α (fun f => x f + t)‖ = ‖K' v α x‖ := by
    by_cases hmask : d.mask v α
    · simpa only [K', K, sourceRGRawMaskedInput, ite_eq_left hmask, norm_mul] using
        congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·) (hInputs.ordinaryTranslation v hv α x t)
    · simp [K', K, sourceRGRawMaskedInput, hmask]
  obtain ⟨G, _⟩ := S.exists_rescaledGramControl hR hD
  let marked (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (y f).2)) *
      ((s ^ 2)⁻¹ * ‖K' root (fun f => (y f).1) (fun f => (y f).2)‖)
  have hMark : Summable marked ∧ (∑' y, marked y) ≤ N root := hInputs.markedMass
  have hcoeff (v : Fin (r + 1)) (y : Fin (a.words v).length → JetLeg × (ℤ × ℤ)) :
      ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' v (fun f => (y f).1) (fun f => (y f).2)‖ =
        (s ^ 2)⁻¹ * ‖K' v (fun f => (y f).1) (fun f => (y f).2)‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  have hOrd v (hv : v ≠ root) :
      let mass (y : Y v) :=
        ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' v (fun f => (y.val f).1) (fun f => (y.val f).2)‖ *
          jetPositionWeight κ s (fun f => (y.val f).2)
      Summable mass ∧ (∑' y, mass y) ≤ N v := by
    simpa only [hcoeff] using hInputs.ordinaryMass v hv
  have hMark' : Summable (fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' root (fun f => (y f).1) (fun f => (y f).2)‖ *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (y f).2))) := by
    apply hMark.1.congr
    intro y
    dsimp only [marked]
    rw [hcoeff, mul_comm]
  have hMass := hsample j S.sourceRescaledTreeRows G hκ le_rfl a root pivot contracted slot
    hcontracted hslot hb K' hK N hOrd hMark'
  dsimp only at hMass
  simp only [mul_one] at hMass
  have hMarkedSum :
      (∑' y : Fin (a.words root).length → JetLeg × (ℤ × ℤ),
        ‖(((s ^ 2)⁻¹ : ℝ) : ℂ) * K' root (fun f => (y f).1) (fun f => (y f).2)‖ *
          jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun f => (y f).2))) =
        ∑' y, marked y := by
    apply tsum_congr
    intro y
    dsimp only [marked]
    rw [hcoeff, mul_comm]
  refine ⟨hMass.1, hMass.2.trans ?_⟩
  rw [hMarkedSum]
  apply mul_le_mul_of_nonneg_left hMark.2
  have hOne : ∀ v ∈ Finset.univ.erase root, 0 ≤ N v := by
    intro v hv
    have hm := (hInputs.ordinaryMass v (Finset.ne_of_mem_erase hv)).2
    exact (tsum_nonneg (fun _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (norm_nonneg _))
      (Real.exp_nonneg _))).trans hm
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
    (mul_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity))
      (Finset.prod_nonneg hOne)) (pow_nonneg (mul_nonneg S.line_pos.le S.scale_pos.le) _)))

end TiltedIsing.Impl.RG
