-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairRetained
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # All field degrees in a fixed-tuple branching step -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- At every branching arity, sum the signed two-source datum masses
over complete and retained degrees. The scalar allocation weights
retain the exponential gain from a newly merged pair. -/
theorem sourceRGOutgoingFixedMarkTaylorDatumMass_branching_sum_le_of_twoSourceMerger
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    {r : ℕ} (hr : 0 < r)
    (B : (Fin 2 → Fin (r + 1)) → (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let κAlloc (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)
    let amp (o : Fin 2 → Fin (r + 1)) := if split o then Real.exp (-t) else 1
    ∀ (_G : ∀ o, JetKernelTreeShellControl (sourceRGPairing D g j) (κAlloc o) s Cint Cgram),
    (∀ (o : Fin 2 → Fin (r + 1)) (l b : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight (κAlloc o) s (l.2 - b.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order))) →
    (∀ o, (sourceRGSourceFreeInput D g H V j).FiniteAt (κAlloc o) ρ s) →
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    (∀ o, SourceRGRunningFixedMarkBudget D g H V w j (κAlloc o) (B o)) →
    H.normalization j ≠ 0 →
    let a := 1 / Real.sqrt (2 * ‖H.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    a + 4 * τ ≤ 1 →
    let U := sourceRGSourceFreeInput D g H V j
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    ∀ (labels : ∀ (o : Fin 2 → Fin (r + 1)) i, Fin (count o i) ≃ {k : Fin 2 // o k = i}),
    let marked (o : Fin 2 → Fin (r + 1)) := Finset.univ.image o
    let incoming (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) (d : ℕ) :=
      (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
        (if count o i = 0 then (U.degreeNorm (κAlloc o) s d).toReal
         else B o (d + 2) (count o i) (fun l => ec (labels o i l).val))
    (∀ o i, Summable (incoming o i)) →
    let mass (d : JetKernelOneStepColorDatum (r + 1)) :=
      sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e
    Summable mass ∧ (∑' d, mass d) ≤
      (2 / ((r + 1 : ℕ) * (r : ℝ)) * (Cint / Cgram) ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
        ∑ o : Fin 2 → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
          ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, ∑' d, incoming o i d := by
  classical
  intro s ec split κAlloc t amp G hpoint hU w hAnalytic hB hζ a τ hReserve U count labels
    marked incoming hIncoming mass
  let G' := G (fun _ => 0)
  have hs := G'.scale_pos
  have hc := G'.gram_pos
  have hi := G'.line_pos
  have hAmp (o : Fin 2 → Fin (r + 1)) : 0 ≤ amp o := by
    unfold amp
    split_ifs <;> positivity
  let alloc (o : Fin 2 → Fin (r + 1)) :=
    ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) * amp o *
      ((Cpoint / Cint) * s) ^ ((marked o).card - 1)
  have ha (o : Fin 2 → Fin (r + 1)) : 0 ≤ alloc o := by
    have := hAmp o
    unfold alloc
    positivity
  have hA (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) (d : ℕ) : 0 ≤ incoming o i d := by
    unfold incoming
    apply mul_nonneg (by split_ifs <;> positivity)
    split_ifs with hcount
    · exact ENNReal.toReal_nonneg
    · have hb := (hB o (d + 2) (count o i) (fun l => ec (labels o i l).val) (by omega) hcount).2
      have hsum : 0 ≤ (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j (κAlloc o)
          (f := d + 2) (fun _ => True) (fun l => ec (labels o i l).val) z) :=
        tsum_nonneg fun z => by unfold sourceRGMixedRunningFixedMarkRow; positivity
      exact nonneg_of_mul_nonneg_right (hsum.trans hb)
        (show (0 : ℝ) < (d + 2).factorial by positivity)
  let C := 2 / ((r + 1 : ℕ) * (r : ℝ)) * (Cint / Cgram) ^ r * (1 / 2 : ℝ) ^ (r + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  let G₀ (degree : Fin (r + 1) → ℕ) := ∑ o, alloc o * ∏ i, incoming o i (degree i)
  have hProd (o : Fin 2 → Fin (r + 1)) := jetKernelOneStep_fintype_product_rows
    (incoming o) (fun i => ∑' d, incoming o i d) (hA o) (hIncoming o) (fun _ => le_rfl)
  have hG : Summable G₀ :=
    summable_sum fun o _ => (hProd o).1.mul_left _
  let K (n : Fin (r + 1) → ℕ) := Σ v : {v // v ∈ jetKernelOneStepRetainedBox n},
    Σ S : JetKernelOneStepSelections (fun i => n i + 2) v.val,
      JetKernelOneStepColorFiber n v.val S
  let Eidx : JetKernelOneStepColorDatum (r + 1) ≃ (Σ n, K n) :=
    jetKernelOneStepCanonicalEquiv (Nat.succ_pos r)
  let terms (degree : Fin (r + 1) → ℕ) :=
    ∑ v : {v // v ∈ jetKernelOneStepRetainedBox degree},
      ∑ S, ∑ b, mass (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree v.val S b)
  have hNonneg (d : JetKernelOneStepColorDatum (r + 1)) : 0 ≤ mass d :=
    sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg D g H V w j κ hρ.le d e
  have hDegree (degree : Fin (r + 1) → ℕ) : terms degree ≤ C * G₀ degree := by
    let term (v : Fin (r + 1) → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - v i)) : ℝ) *
        ∏ i, ((degree i + 2).choose (v i) : ℝ) * a ^ (v i) * τ ^ (degree i + 2 - v i)
    let datum (v : {v // v ∈ jetKernelOneStepRetainedBox degree})
        (S : JetKernelOneStepSelections (fun i => degree i + 2) v.val)
        (b : JetKernelOneStepColorFiber degree v.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree v.val S b
    let F := 2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)
    have hterm (v : {v // v ∈ jetKernelOneStepRetainedBox degree}) :
        ∑ S, ∑ b, mass (datum v S b) ≤ F * term v.val * G₀ degree := by
      have h := sourceRGOutgoingFixedMarkTaylorDatumMass_retained_sum_le_of_twoSourceMerger
        Q Kf L M sites y D g H V j hκ hρ hCpoint degree v B e G hpoint hU hAnalytic hB hζ labels
      simpa only [F, term, G₀, alloc, mass, ← mul_assoc] using h
    change (∑ v : {v // v ∈ jetKernelOneStepRetainedBox degree}, ∑ S, ∑ b,
      mass (datum v S b)) ≤ _
    refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    have hfactor : F * (∑ v : {v // v ∈ jetKernelOneStepRetainedBox degree}, term v.val) =
        jetKernelOneStepCountedBranching (fun i => degree i + 2) a τ (Cint / Cgram) / 2 := by
      rw [Finset.sum_coe_sort]
      unfold jetKernelOneStepCountedBranching
      change F * (∑ v ∈ jetKernelOneStepRetainedBox degree, term v) =
        (4 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ) *
          ∑ v ∈ jetKernelOneStepRetainedBox degree, term v) / 2
      unfold F
      ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun o _ =>
      mul_nonneg (ha o) (Finset.prod_nonneg fun i _ => hA o i _))
    have hb := jetKernelOneStep_counted_branching_reserve (fun i => degree i + 2)
      (show 2 ≤ r + 1 by omega) a τ (Cint / Cgram) (by unfold a; positivity)
      (by unfold τ; positivity) (by positivity) hReserve
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine hb.trans_eq ?_
    simp only [show r + 1 - 1 = r by omega]
    unfold C
    ring
  have ht := (hG.mul_left C).of_nonneg_of_le (fun degree => Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun b _ => hNonneg _) hDegree
  have hSumF (degree : Fin (r + 1) → ℕ) :
      (∑' u : K degree, mass (Eidx.symm ⟨degree, u⟩)) = terms degree := by
    change (∑' u :
        Σ v : {v // v ∈ jetKernelOneStepRetainedBox degree},
          Σ S : JetKernelOneStepSelections (fun i => degree i + 2) v.val,
            JetKernelOneStepColorFiber degree v.val S,
        mass (Eidx.symm ⟨degree, u⟩)) = _
    rw [tsum_fintype]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_sigma]
    rfl
  have hSum : Summable mass := Eidx.symm.summable_iff.mp
    ((summable_sigma_of_nonneg (fun d => hNonneg (Eidx.symm d))).mpr
      ⟨fun d => by
        have : Finite (K d) := by unfold K; infer_instance
        exact Summable.of_finite,
        by simpa only [hSumF] using ht⟩)
  refine ⟨hSum, ?_⟩
  calc
    _ = ∑' degree, terms degree := by
      rw [← Eidx.symm.tsum_eq mass]
      change (∑' d, (mass ∘ Eidx.symm) d) = _
      rw [(Eidx.symm.summable_iff.mpr hSum).tsum_sigma]
      exact tsum_congr hSumF
    _ ≤ ∑' degree, C * G₀ degree := ht.tsum_le_tsum hDegree (hG.mul_left C)
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ hC
      unfold G₀
      rw [Summable.tsum_finsetSum (fun o _ => (hProd o).1.mul_left _)]
      apply Finset.sum_le_sum
      intro o _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hProd o).2 (ha o)

end TiltedIsing.Impl.RG

end
