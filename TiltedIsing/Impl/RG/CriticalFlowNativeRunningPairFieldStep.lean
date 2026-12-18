-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairArity
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairStep
import all TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairArity
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # One step of the native two-source field -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The self contraction keeps both source marks on the same child. -/
theorem runningSourceWickDatumMass_self_le_of_pairWordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint X : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l z : JetLeg × (ℤ × ℤ), ‖(sourceRGPairing T.native T.shells j).value l z‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - z.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + z.1.2.order)))
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let ec := Subtype.val ∘ e
    (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ (infraredScale T.native.shell j) →
    T.prescription.normalization j ≠ 0 →
    1 / Real.sqrt (2 * ‖T.prescription.normalization j‖) + Real.sqrt Cgram / ρ ≤ 4 / 5 →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    let word {m : ℕ} (e' : Fin m → CoefficientRgEdge) := T.runningSourceWordRow j κ ρ e'
    (∀ {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word e')) →
    (∀ σ : Equiv.Perm (Fin 2), ∑' z, word (ec ∘ σ) z ≤ X) →
    (∑' d : JetKernelOneStepCanonicalSelfIndex,
      T.runningSourceWickDatumMass j κ ρ d.datum e) ≤
        (2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2) * X := by
  classical
  intro ec hU hζ hSelf hAnalytic word hWord hPair
  let B (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    (∑' z, T.runningSourceFixedRow j κ (n := f) (fun _ => True) e' z) /
      (f.factorial : ℝ)
  have hDegree := runningSourcePair_degree_of_summable T j κ hρ
    (fun hm t => hWord hm t)
  let labels (o : Fin 2 → Fin 1) (i : Fin 1) := (Fintype.equivFin {k : Fin 2 // o k = i}).symm
  let o : Fin 2 → Fin 1 := fun _ => 0
  let N := Fintype.card {k : Fin 2 // o k = 0}
  let perm : {k : Fin 2 // o k = 0} ≃ Fin 2 :=
    ⟨Subtype.val, fun k => ⟨k, rfl⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  have hN : N = 2 := (Fintype.card_congr perm).trans (Fintype.card_fin _)
  let child (k : Fin N) := ec (labels o 0 k).val
  have hRel (n : ℕ) (hn : n = 2) (p : Fin n ≃ Fin 2) :
      (∑' z, word (ec ∘ p) z) ≤ X := by
    subst n
    exact hPair p
  have hChild : (∑' z, word child z) ≤ X := hRel N hN ((labels o 0).trans perm)
  have hChildDegree := hDegree.2 (show N ≠ 0 by omega) child
  have h := T.runningSourceWickDatumMass_self_le_of_fixedRows j σ hσ hMarkedNorm hρ G hpoint hCpoint
    B (0 : Fin 2) e hU hAnalytic (fun f m t hf hm => hDegree.1 f m t hf hm.ne')
    hζ hSelf labels hChildDegree.1
  let cs := 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
  have hcs : 0 ≤ cs := mul_nonneg
    (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _)
  change (∑' d : JetKernelOneStepCanonicalSelfIndex,
      T.runningSourceWickDatumMass j κ ρ d.datum e) ≤ cs * X
  exact h.2.trans (mul_le_mul_of_nonneg_left (hChildDegree.2.trans_le hChild) hcs)

/-- One sampled step preserves the earlier merger mass in the carry
coefficient. A new merger is bounded by the squared singleton mass,
one additional power of the shell scale and the connecting exponential
at that scale. -/
theorem runningSourceFieldDifference_pair_step_of_countedTaylor
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint u X Y : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ec := Subtype.val ∘ e
    let R := Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)))
    let θ := (Cpoint / Cint) * s
    let lam := (Cint / Cgram) / 2
    ∀ (G : ∀ b : Bool, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j)
      (if b then 2 * κ else κ) s Cint Cgram),
    (∀ (b : Bool) (l z : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing T.native T.shells j).value l z‖ *
        jetKernelOneStepLineWeight (if b then 2 * κ else κ) s (l.2 - z.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + z.1.2.order))) →
    (∀ b : Bool, U.FiniteAt (if b then 2 * κ else κ) ρ s ∧
      (U.normAt (if b then 2 * κ else κ) ρ s).toReal ≤ u) →
    T.prescription.normalization j ≠ 0 →
    1 / Real.sqrt (2 * ‖T.prescription.normalization j‖) + Real.sqrt Cgram / ρ ≤ 4 / 5 →
    1 / Real.sqrt (2 * ‖T.prescription.normalization j‖) + 4 * (Real.sqrt Cgram / ρ) ≤ 1 →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    let word {m : ℕ} (b : Bool) (e' : Fin m → CoefficientRgEdge) :=
      T.runningSourceWordRow j (if b then 2 * κ else κ) ρ e'
    (∀ (b : Bool) {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word b e')) →
    (∀ σ : Equiv.Perm (Fin 2), ∑' z, word false (ec ∘ σ) z ≤ X) →
    (∀ e' : Fin 1 → CoefficientRgEdge, ∑' z, word true e' z ≤ Y) →
    ((∑' z, T.runningSourceWordRow (j + 1) κ ρ ec z) ≤
      ‖T.prescription.normalization j‖⁻¹ * (∑' z, word false ec z) +
        (∑' d : JetKernelOneStepCanonicalSelfIndex, T.runningSourceWickDatumMass j κ ρ d.datum e) +
        ∑' d : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), T.runningSourceWickDatumMass j κ ρ d.2 e) →
    lam * u < 1 →
    let t := lam * u
    let a := ‖T.prescription.normalization j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
    (∑' z, T.runningSourceWordRow (j + 1) κ ρ ec z) ≤
      (a + t / (1 - t)) * X + R * θ * Y ^ 2 * lam / (1 - t) := by
  classical
  intro s U ec R θ lam G hpoint hU hζ hSelf hBranch hAnalytic word hWord hPair hSingle
    hExact hsmall t a
  have hLine := (G false).line_pos
  have hGram := (G false).gram_pos
  have hScale := (G false).scale_pos
  have hlam : 0 ≤ lam := by unfold lam; positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  let cs := 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
  have hSelfMass : (∑' d : JetKernelOneStepCanonicalSelfIndex,
      T.runningSourceWickDatumMass j κ ρ d.datum e) ≤ cs * X :=
    T.runningSourceWickDatumMass_self_le_of_pairWordBudget j σ hσ hMarkedNorm hρ hCpoint (G false) (hpoint false) e (hU false).1
    hζ hSelf hAnalytic (hWord false) hPair
  have hMass := T.runningSourceWickDatumMass_arity_le_of_pairMerger j σ hσ hMarkedNorm hκ hρ hCpoint hu hX hY e
    G hpoint hU hζ hBranch hAnalytic hWord hPair hSingle
  let mass (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) :=
    T.runningSourceWickDatumMass j κ ρ d e
  have hBranchMass : (∑' d : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), mass d.1 d.2) ≤
      X * (t / (1 - t)) + R * θ * Y ^ 2 * lam / (1 - t) :=
    sumTwoSourceBranching mass
      (fun _ d => T.runningSourceWickDatumMass_nonneg j κ hρ.le d e)
      hu hX hY hθ (Real.exp_nonneg _) hlam hsmall hMass
  exact combineTwoSourceStep hExact (inv_nonneg.mpr (norm_nonneg _))
    (hPair (Equiv.refl _)) hSelfMass hBranchMass

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
