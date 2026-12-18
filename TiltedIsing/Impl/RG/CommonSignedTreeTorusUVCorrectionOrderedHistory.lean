-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionHistoryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
import Mathlib.Tactic

/-! # The signed allocated history of the physical cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

private theorem mixedInitialChild_eq_orderedWord
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (V : JetKernel p)
    {d m : ℕ} (mask : (Fin d → JetLeg) → Prop) (α : Fin d → JetLeg) (x : Fin d → Pt)
    (tuple : Fin m → CoefficientRgEdge) (word : SourceWord) (hw : List.ofFn tuple = word) :
    let U : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | i :: is => firstStepOrderedSourceEndpoint w p (i, is)
    sourceRGMixedInitialChild w V mask α x tuple = if mask α then U word d α x else 0 := by
  intro U
  have hlen : m = word.length := by
    simpa only [List.length_ofFn] using congrArg List.length hw
  subst m
  have he : tuple = word.get := List.ofFn_inj.mp (hw.trans (List.ofFn_get word).symm)
  subst tuple
  cases word <;> rfl

/-- The allocated correction history from the ordered kernel recursion
has the weighted field bound with the original occurrence multiplicities.
Both the connected factorial and the contact or split source factorial
multiply the signed Wick history on its actual compensated input.
§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalUVCorrection_orderedHistory_mass_le_of_outerBudgets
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
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (degree : Fin (r + 1) → ℕ)
    (length : ∀ i, (a.words i).length = degree i + 2)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    (rootMark : Fin e.length) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin e.length) (hm : ∀ i, owner (mark i) = i.val.val) :
    let s := infraredScale O.shell 0
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let U : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | i :: is => firstStepOrderedSourceEndpoint w O.shell.p (i,is)
    let K (i : Fin (r+1)) := sourceRGRawMaskedInput a mask (fun j => U (subword e owner j)) i
    let N (i : Fin (r + 1)) :=
      if (subword e owner i).length = 0 then
        (V.maskedDegreeNorm κ s (degree i) (fun α => mask i (fun j => α (Fin.cast (length i) j)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (a.words i).length (subword e owner i).length /
        (a.words i).length.factorial
    let alloc := sourceAllocationFactor owner / ((r+1).factorial : ℝ)
    let row (z : Fin (q + q + n) → JetLeg × Pt) :=
      let C := jetKernelOneStepCovariance gc.value (fun j => z (Fin.castAdd n j))
      let α := fun j => (z (sourceRetainedBlock q n j)).1
      let x := fun j => (z (sourceRetainedBlock q n j)).2
      (s ^ 2)^r * sourceRGFixedMarkOutgoingWeight κ s x e.get *
        (‖(alloc : ℂ) * (jetKernelOneStepDatumNormalization a *
          ((s : ℂ)^jetWordOrder α *
            (jetKernelOneStepInputProduct a K z *
              renormalizedVertexBBFChannel a C h.1.val h.2.val)))‖ / (n.factorial : ℝ))
    Summable row ∧ (∑' z, row z) ≤ alloc *
      ((Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) * ∏ i, N i) := by
  intro s gc w U K N alloc row
  have hWords (i : Fin (r+1)) : ∃ k, ∃ labels : Fin k ≃ {j : Fin e.length // owner j = i},
      List.ofFn (fun l => e.get (labels l).val) = subword e owner i := by
    obtain ⟨k, labels, he⟩ := sourceAllocatedDirections_exists_enumeration owner i
    exact ⟨k, labels, (he e.get).symm⟩
  choose count labels hlist using hWords
  have hcount (i : Fin (r+1)) : count i = (subword e owner i).length := by
    simpa only [List.length_ofFn] using congrArg List.length (hlist i)
  let K' (i : Fin (r+1)) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) :=
    sourceRGMixedInitialChild w V (mask i) α x (fun l => e.get (labels i l).val)
  have hK : K' = K := by
    funext i α x
    exact mixedInitialChild_eq_orderedWord w V (mask i) α x _ _ (hlist i)
  let g (child : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ) (z : Fin (q + q + n) → JetLeg × Pt) :=
    let C := jetKernelOneStepCovariance gc.value (fun j => z (Fin.castAdd n j))
    let α := fun j => (z (sourceRetainedBlock q n j)).1
    let x := fun j => (z (sourceRetainedBlock q n j)).2
    (s ^ 2)^r * sourceRGFixedMarkOutgoingWeight κ s x e.get *
      (‖jetKernelOneStepDatumNormalization a *
        ((s : ℂ)^jetWordOrder α *
          (jetKernelOneStepInputProduct a child z *
            renormalizedVertexBBFChannel a C h.1.val h.2.val))‖ / (n.factorial : ℝ))
  have hG := physicalUVCorrection_history_mass_le_of_outerBudgets Q Kf L M sites y
    O V a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU a mask h root degree length
    owner e.get count labels rootMark hr pins mark hm
  simp only [hcount] at hG
  have hg' : Summable (g K') ∧ (∑' z, g K' z) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) * ∏ i, N i := hG
  rw [hK] at hg'
  have ha : 0 ≤ alloc := div_nonneg (sourceAllocationFactor_le_one owner).1 (by positivity)
  have hrw : row = fun z => alloc * g K z := by
    funext z
    dsimp only [row, g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    ring
  rw [hrw, tsum_mul_left]
  exact ⟨hg'.1.mul_left _, mul_le_mul_of_nonneg_left hg'.2 ha⟩

end TiltedIsing.Impl.RG.Packet3

