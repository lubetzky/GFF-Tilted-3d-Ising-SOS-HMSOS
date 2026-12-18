-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeDatumEnvelope
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative

/-! # Relative emitted mass with the actual labelled source allocations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The row of one source allocation on the native relative word. -/
@[expose] noncomputable def emittedNativeAllocatedDatumRow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (pin : Fin d.external)
    (typ : Fin m → Fin 3) (owner : Fin m → Fin (r+1)) (κ s : ℝ)
    (z : CorrectionRetainedWord pin m) : ℝ :=
  let v (j : Fin m) := (selectedPatchFourierCoord (z.2 j), typ j)
  correctionRetainedWordWeight κ s z *
    vacuumPlanarCorrectionDatumEnvelope d.family g.value
      (sourceRGRawMaskedInput d.family d.mask (fun i => U (sourceAllocatedDirections owner v i)))
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)

/-- The mass of an allocated datum spends the relative child budgets
with their original masks. The enumeration of each source allocation
respects the order of the original labelled source word. -/
theorem emittedNativeAllocatedDatumRow_mass_le_of_relativeChildren
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (pin : Fin d.external)
    (typ : Fin m → Fin 3) (owner : Fin m → Fin (r+1))
    (count : Fin (r+1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i})
    (hList : ∀ (v : Fin m → CoefficientRgEdge) i,
      List.ofFn (fun j => v (labels i j).val) =
        sourceAllocatedDirections owner v i)
    (start : (i : Fin (r+1)) → Fin (d.family.words i).length) :
    let child (i : Fin (r+1)) (z : CorrectionRetainedWord (start i) (count i)) :=
      if d.mask i (Prod.fst ∘ z.1.val) then
        correctionRelativeSourceMass U (start i) (fun j => typ (labels i j).val) κ s z
      else 0
    (∀ i, Summable (child i)) →
    let row := emittedNativeAllocatedDatumRow g U d pin typ owner κ s
    let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    Summable row ∧ (∑' u, row u) ≤ (Fintype.card J : ℝ) *
      ((Cg*s)^(d.pairs-r) * (Ci*s)^r * (∏ i, ∑' z, child i z) / (s^2)^r) := by
  intro child hChild row J
  have h := emittedNativeDatumEnvelope_mass_le_of_maskedRelativeChildren G U hU d pin owner typ
    count labels start hChild
  simp only at h
  have he (z : CorrectionRetainedWord pin m) :
      correctionRetainedWordWeight κ s z * vacuumPlanarCorrectionDatumEnvelope d.family g.value
        (fun i a x => if d.mask i a then
          U (List.ofFn fun j => (selectedPatchFourierCoord (z.2 (labels i j).val), typ (labels i j).val))
            (d.family.words i).length a x else 0)
        (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) = row z := by
    unfold row emittedNativeAllocatedDatumRow sourceRGRawMaskedInput
    apply congrArg (correctionRetainedWordWeight κ s z * ·)
    congr 1
    funext i a x
    rw [hList (fun j => (selectedPatchFourierCoord (z.2 j), typ j)) i]
  exact ⟨h.1.congr he, (tsum_congr (fun z => (he z).symm)).trans_le h.2⟩

/-- The choice of a source enumeration is made for the allocation,
so it works for every assignment of source sites in the relative sum. -/
theorem emittedNative_allocation_enumeration {m r : ℕ}
    (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :
    ∃ k, ∃ labels : Fin k ≃ {j : Fin m // owner j = i},
      ∀ v : Fin m → CoefficientRgEdge, List.ofFn (fun j => v (labels j).val) =
        sourceAllocatedDirections owner v i := by
  obtain ⟨k, labels, h⟩ := sourceAllocatedDirections_exists_enumeration owner i
  exact ⟨k, labels, fun v => (h v).symm⟩

/-- Reindexing a word written by List.ofFn preserves each allocated
subword, including the order of coinciding source labels. -/
theorem emittedNative_subword_ofFn {m r : ℕ} (v : Fin m → CoefficientRgEdge)
    (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :
    subword (List.ofFn v) (fun j => owner (Fin.cast List.length_ofFn j)) i =
      sourceAllocatedDirections owner v i := by
  unfold subword sourceAllocatedDirections
  apply congrArg (fun l : List (Fin (r+1) × CoefficientRgEdge) =>
    l.filterMap fun p => if p.1 = i then some p.2 else none)
  rw [List.ofFn_congr (List.length_ofFn : (List.ofFn v).length = m)]
  congr 1
  funext j
  simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]

end TiltedIsing.Impl.RG.Packet3

