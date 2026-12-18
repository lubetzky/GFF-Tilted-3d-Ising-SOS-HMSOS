-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairCounted
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkEvolution
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSelf
import Mathlib.Tactic

/-! # Advancing the actual two-source field coefficient -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The self contraction keeps both source marks on the same child. -/
theorem sourceRGOutgoingFixedMarkTaylorMass_self_le_of_pairBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint X : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l z : JetLeg × (ℤ × ℤ), ‖(sourceRGPairing D g j).value l z‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - z.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + z.1.2.order)))
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let ec := Subtype.val ∘ e
    (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j) →
    H.normalization j ≠ 0 →
    1 / Real.sqrt (2 * ‖H.normalization j‖) + Real.sqrt Cgram / ρ ≤ 4 / 5 →
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    let word {m : ℕ} (e' : Fin m → CoefficientRgEdge) :=
      let T := coefficientRgSourceTupleSupport e'
      let eT (i : Fin m) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D g H V w j κ ρ eT
    (∀ {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word e')) →
    (∀ σ : Equiv.Perm (Fin 2), ∑' z, word (ec ∘ σ) z ≤ X) →
    (∑' d : JetKernelOneStepCanonicalSelfIndex,
      sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d.datum e) ≤
        (2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2) * X := by
  classical
  intro w ec hU hζ hSelf hAnalytic word hWord hPair
  let B (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := f) (fun _ => True) e' z) /
      (f.factorial : ℝ)
  have hDegree := sourceRGFixedMarkIncomingDegree_of_summable D g H V w j κ hρ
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
  have h := sourceRGOutgoingFixedMarkTaylorDatumMass_self_sum_le_of_fixedMarkBudget
    Q Kf L M sites y D g H V j hρ G hpoint hU hCpoint
    B (0 : Fin 2) e hAnalytic hDegree.1 hζ hSelf labels hChildDegree.1
  let cs := 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
  have hcs : 0 ≤ cs := mul_nonneg
    (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _)
  change (∑' d : JetKernelOneStepCanonicalSelfIndex,
      sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d.datum e) ≤ cs * X
  exact h.2.trans (mul_le_mul_of_nonneg_left (hChildDegree.2.trans_le hChild) hcs)

private theorem sumTwoSourceBranching {I : ℕ → Type*}
    (f : (r : ℕ) → I r → ℝ) (hf : ∀ r d, 0 ≤ f r d)
    {u X Y θ R lam : ℝ} (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hθ : 0 ≤ θ)
    (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hsmall : lam * u < 1)
    (hArity : ∀ r : ℕ, Summable (f r) ∧
      (∑' d, f r d) ≤ (lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        ((r + 2 : ℕ) * (X * u ^ (r + 1)) +
          ((r + 2 : ℕ) : ℝ) ^ 2 / 2 * (R * θ * Y ^ 2 * u ^ r))) :
    (∑' d : Σ r, I r, f d.1 d.2) ≤
      X * (lam * u / (1 - lam * u)) + R * θ * Y ^ 2 * lam / (1 - lam * u) := by
  have hA := sourceAllocation_twoSource_branchingMajorant_le hu hX hY hθ hR hlam hsmall
  have hOuter := hA.1.of_nonneg_of_le (fun r => tsum_nonneg (hf r)) (fun r => (hArity r).2)
  have hSum : Summable fun d : Σ r, I r => f d.1 d.2 :=
    (summable_sigma_of_nonneg fun d => hf d.1 d.2).mpr ⟨fun r => (hArity r).1, hOuter⟩
  rw [hSum.tsum_sigma]
  exact (hOuter.tsum_le_tsum (fun r => (hArity r).2) hA.1).trans hA.2

private theorem combineTwoSourceStep {next curr self branch inv cs T N X : ℝ}
    (hNext : next ≤ inv * curr + self + branch) (hInv : 0 ≤ inv)
    (hCurr : curr ≤ X) (hSelf : self ≤ cs * X) (hBranch : branch ≤ X * T + N) :
    next ≤ (inv + cs + T) * X + N := by
  exact hNext.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hCurr hInv) hSelf) hBranch).trans_eq (by ring))

set_option backward.isDefEq.respectTransparency false in
/-- One sampled step preserves the earlier merger mass in the carry
coefficient. A new merger is bounded by the squared singleton mass,
one additional power of the shell scale and the connecting exponential
at that scale. -/
theorem sourceRGSourceFieldDifference_pair_step_of_countedTaylor
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint u X Y : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let U := sourceRGSourceFreeInput D g H V j
    let ec := Subtype.val ∘ e
    let R := Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)))
    let θ := (Cpoint / Cint) * s
    let lam := (Cint / Cgram) / 2
    ∀ (G : ∀ b : Bool, JetKernelTreeShellControl (sourceRGPairing D g j)
      (if b then 2 * κ else κ) s Cint Cgram),
    (∀ (b : Bool) (l z : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing D g j).value l z‖ *
        jetKernelOneStepLineWeight (if b then 2 * κ else κ) s (l.2 - z.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + z.1.2.order))) →
    (∀ b : Bool, U.FiniteAt (if b then 2 * κ else κ) ρ s ∧
      (U.normAt (if b then 2 * κ else κ) ρ s).toReal ≤ u) →
    H.normalization j ≠ 0 →
    1 / Real.sqrt (2 * ‖H.normalization j‖) + Real.sqrt Cgram / ρ ≤ 4 / 5 →
    1 / Real.sqrt (2 * ‖H.normalization j‖) + 4 * (Real.sqrt Cgram / ρ) ≤ 1 →
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    let word {m : ℕ} (b : Bool) (e' : Fin m → CoefficientRgEdge) :=
      let T := coefficientRgSourceTupleSupport e'
      let eT (i : Fin m) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D g H V w j (if b then 2 * κ else κ) ρ eT
    (∀ (b : Bool) {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word b e')) →
    (∀ σ : Equiv.Perm (Fin 2), ∑' z, word false (ec ∘ σ) z ≤ X) →
    (∀ e' : Fin 1 → CoefficientRgEdge, ∑' z, word true e' z ≤ Y) →
    SourceRGFixedMarkWordStepAt D g H V w j κ ρ →
    lam * u < 1 →
    ∑' z, sourceRGFixedMarkWordRow D g H V w j κ ρ e z ≤ X →
    Summable (sourceRGFixedMarkWordRow D g H V w j κ ρ e) →
    let t := lam * u
    let a := ‖H.normalization j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
    (∑' z, sourceRGFixedMarkWordRow D g H V w (j + 1) κ ρ e z) ≤
      (a + t / (1 - t)) * X + R * θ * Y ^ 2 * lam / (1 - t) := by
  classical
  intro s w U ec R θ lam G hpoint hU hζ hSelf hBranch hAnalytic word hWord hPair hSingle
    hStep hsmall hwX hwS t a
  have hLine := (G false).line_pos
  have hGram := (G false).gram_pos
  have hScale := (G false).scale_pos
  have hlam : 0 ≤ lam := by unfold lam; positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  let cs := 2 * jetKernelOneStepSelfConstant * (Real.sqrt Cgram / ρ) ^ 2
  have hSelfMass : (∑' d : JetKernelOneStepCanonicalSelfIndex,
      sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d.datum e) ≤ cs * X :=
    sourceRGOutgoingFixedMarkTaylorMass_self_le_of_pairBudget
    Q Kf L M sites y D g H V j hρ hCpoint (G false) (hpoint false) e (hU false).1
    hζ hSelf hAnalytic (hWord false) hPair
  have hMass := sourceRGOutgoingFixedMarkTaylorMass_branching_le_of_twoSourceMerger
    Q Kf L M sites y D g H V j hκ hρ hCpoint hu hX hY e
    G hpoint hU hζ hBranch hAnalytic hWord hPair hSingle
  let mass (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) :=
    sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e
  have hBranchMass : (∑' d : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), mass d.1 d.2) ≤
      X * (t / (1 - t)) + R * θ * Y ^ 2 * lam / (1 - t) :=
    sumTwoSourceBranching mass
      (fun _ d => sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le d e)
      hu hX hY hθ (Real.exp_nonneg _) hlam hsmall hMass
  have hNorm : (∑' z, sourceRGFixedMarkWordRow D g H V w (j + 1) κ ρ e z) ≤
      ‖H.normalization j‖⁻¹ * (∑' z, sourceRGFixedMarkWordRow D g H V w j κ ρ e z) +
        (∑' d : JetKernelOneStepCanonicalSelfIndex,
          sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d.datum e) +
        ∑' d : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2), mass d.1 d.2 :=
    (hStep (by decide : (2 : ℕ) ≠ 0) e hwS).2
  exact combineTwoSourceStep hNorm (inv_nonneg.mpr (norm_nonneg _)) hwX hSelfMass hBranchMass

end TiltedIsing.Impl.RG

end
