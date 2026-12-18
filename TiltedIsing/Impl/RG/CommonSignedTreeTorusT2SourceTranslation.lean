-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Source
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import Mathlib.Tactic

/-! # Source translation through the physical preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Translate an ordered edge by the same displacement used for the jets. -/
@[expose] def physicalT2ShiftEdge (t : Pt) (e : CoefficientRgEdge) : CoefficientRgEdge :=
  (e.1 + selectedPatchFourierCoord t,e.2)

theorem physicalT2_anchor_shift (t : Pt) (e : CoefficientRgEdge) :
    anchor (physicalT2ShiftEdge t e) = anchor e + t := by
  ext <;> simp [physicalT2ShiftEdge, anchor, firstTreePlanarOccurrence, blackVertex,
    selectedPatchFourierCoord,add_comm]

/-- A word and all its fields move together, carrying the total
external Fermi character. -/
@[expose] def PhysicalT2SourceCovariant (p : Fin 2 → ℝ × ℝ) (U : SourceWord → Raw) : Prop :=
  ∀ t e, SourceRGRawTranslates p t (U (e.map (physicalT2ShiftEdge t))) (U e)

theorem PhysicalT2SourceCovariant.norm_translate {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (t : Pt) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖U (e.map (physicalT2ShiftEdge t)) n a (fun j => x j+t)‖ = ‖U e n a x‖ := by
  rw [hU t e n a x, norm_mul, renormalizedLatticeCharacter_norm, mul_one]

theorem PhysicalT2SourceCovariant.orderedField {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (g : JetKernelOneStepPairingData p) :
    PhysicalT2SourceCovariant p (Packet3.orderedField g U) := by
  intro t e
  rw [orderedField_map]
  exact orderedField_translates_of_children _ _ (hU t) e

private theorem physicalT2_bilinear_translate {p : Fin 2 → ℝ × ℝ}
    {K L : Raw} {t : Pt} {e : CoefficientRgEdge} (h : SourceRGRawTranslates p t L K)
    (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    bilinear (physicalT2ShiftEdge t e) L a m x = bilinear e K a m x *
      renormalizedLatticeCharacter (jetWordMomentum p (fun i => (a i,m i))) t := by
  simp only [bilinear, physicalT2_anchor_shift, ← add_assoc]
  exact h _ _ _

private theorem physicalT2_bilinearCharacter_jets (p : Fin 2 → ℝ × ℝ)
    (a : Fin 2 → Fin 4) (m m' : Fin 2 → JetMultiIndex) :
    jetWordMomentum p (fun i => (a i,m i)) = jetWordMomentum p (fun i => (a i,m' i)) := rfl

private theorem physicalT2_bilinearRemainder_mul [JetSamplingKernel]
    (D : InfraredShellData) (j : ℕ) (B : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (c : ℂ) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    sourceBilinearSpatialRemainder D j (fun m x => B m x * c) m x =
      sourceBilinearSpatialRemainder D j B m x * c := by
  unfold sourceBilinearSpatialRemainder
  rw [← tsum_mul_right]
  apply tsum_congr
  rintro ⟨u,hu⟩
  rcases u with u | u
  · change carried (fun m x => B m x * c) u = carried B u * c
    unfold carried
    split_ifs <;> simp
  · change taylorCoefficient D j (fun m x => B m x * c) u = taylorCoefficient D j B u * c
    unfold taylorCoefficient
    ring

private theorem physicalT2_liftBilinear_translate {p : Fin 2 → ℝ × ℝ}
    {e : CoefficientRgEdge} {t : Pt} {B B' : SourceBilinearKernel}
    (h : ∀ a m x, B' a m x = B a m x *
      renormalizedLatticeCharacter (jetWordMomentum p (fun i => (a i,m i))) t) :
    SourceRGRawTranslates p t (liftBilinear (physicalT2ShiftEdge t e) B') (liftBilinear e B) := by
  intro n a x
  by_cases hn : n = 2
  · subst n
    have hx : ∀ j, x j+t-anchor (physicalT2ShiftEdge t e) = x j-anchor e := by
      intro j
      rw [physicalT2_anchor_shift]
      abel
    simpa only [liftBilinear, sourceRGRawSector, dite_true, hx] using
      h (fun i => (a i).1) (fun i => (a i).2) (fun i => x i-anchor e)
  · simp only [liftBilinear, sourceRGRawSector, dite_eq_right hn, zero_mul]

/-- The sampled remainder has the same total character as the
unlocalized singleton, including the two independent field positions. -/
theorem physicalT2_sourceR_translate
    (C : KernelChart) (j : ℕ) {e : CoefficientRgEdge} {t : Pt} {K L : Raw}
    (h : SourceRGRawTranslates C.p t L K) :
    SourceRGRawTranslates C.p t (C.sourceR j (physicalT2ShiftEdge t e) L) (C.sourceR j e K) := by
  let R (B : SourceBilinearKernel) :=
    sourceBilinearAlternating (fun a => @sourceBilinearSpatialRemainder C.sampler C.shell j (B a))
  have hB := physicalT2_bilinear_translate (e := e) h
  have hR (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      R (bilinear (physicalT2ShiftEdge t e) L) a m x =
        R (bilinear e K) a m x *
          renormalizedLatticeCharacter (jetWordMomentum C.p (fun i => (a i,m i))) t := by
    unfold R sourceBilinearAlternating jetKernelOneStepAlternating
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    let b := fun i => (a (π i),(m (π i)))
    let c := renormalizedLatticeCharacter (jetWordMomentum C.p (fun i => (a i,m i))) t
    have hc : jetWordMomentum C.p b = jetWordMomentum C.p (fun i => (a i,m i)) :=
      jetWordMomentum_comp C.p (fun i => (a i,m i)) π
    have he : bilinear (physicalT2ShiftEdge t e) L (a ∘ π) =
        fun m x => bilinear e K (a ∘ π) m x * c := by
      funext m' x'
      rw [hB]
      have hJ := (physicalT2_bilinearCharacter_jets C.p (a ∘ π) m' (m ∘ π)).trans hc
      rw [hJ]
    change (Equiv.Perm.sign π : ℂ) *
        @sourceBilinearSpatialRemainder C.sampler C.shell j
          (bilinear (physicalT2ShiftEdge t e) L (a ∘ π)) (m ∘ π) (x ∘ π) = _
    rw [he, @physicalT2_bilinearRemainder_mul C.sampler C.shell j _ _ (m ∘ π) (x ∘ π)]
    exact mul_assoc _ _ _ |>.symm
  intro n a x
  have hL := physicalT2_liftBilinear_translate (e := e) hR n a x
  have hW := physicalT2_liftBilinear_translate (e := e) hB n a x
  change L n a (fun i => x i+t) +
    (liftBilinear (physicalT2ShiftEdge t e) (R (bilinear (physicalT2ShiftEdge t e) L)) n a
      (fun i => x i+t) - liftBilinear (physicalT2ShiftEdge t e)
        (bilinear (physicalT2ShiftEdge t e) L) n a (fun i => x i+t)) = _
  rw [h n a x,hL,hW]
  change _ = (K n a x + (liftBilinear e (R (bilinear e K)) n a x -
    liftBilinear e (bilinear e K) n a x)) * _
  ring

private theorem physicalT2_rawNormalize_translate {p : Fin 2 → ℝ × ℝ}
    {K L : Raw} {t : Pt} (h : SourceRGRawTranslates p t L K) (ζ : ℂ) :
    SourceRGRawTranslates p t (sourceRGRawNormalize ζ L) (sourceRGRawNormalize ζ K) := by
  intro n a x
  simp only [sourceRGRawNormalize, h n a x, mul_assoc]

private theorem physicalT2_symbol_translate {p : Fin 2 → ℝ × ℝ}
    {K L : Raw} {t : Pt} {e : CoefficientRgEdge} (h : SourceRGRawTranslates p t L K)
    (a : Fin 2 → Fin 4) :
    sourceBilinearSymbol a (bilinear (physicalT2ShiftEdge t e) L a) 0 =
      sourceBilinearSymbol a (bilinear e K a) 0 *
        renormalizedLatticeCharacter
          (jetWordMomentum p (fun i => (a i,JetMultiIndex.zero))) t := by
  have hB (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      bilinear (physicalT2ShiftEdge t e) L a m x = bilinear e K a m x *
        renormalizedLatticeCharacter
          (jetWordMomentum p (fun i => (a i,JetMultiIndex.zero))) t := by
    rw [physicalT2_bilinear_translate h, physicalT2_bilinearCharacter_jets p a m
      (fun _ => JetMultiIndex.zero)]
  unfold sourceBilinearSymbol
  simp_rw [hB, mul_right_comm _ (renormalizedLatticeCharacter _ _), tsum_mul_right,
    mul_right_comm _ (renormalizedLatticeCharacter _ _), Finset.sum_mul]

private theorem physicalT2_sourceLocal_translate {p : Fin 2 → ℝ × ℝ}
    {K L : Raw} {t : Pt} {e : CoefficientRgEdge} (h : SourceRGRawTranslates p t L K) (ζ : ℂ) :
    let read (e : CoefficientRgEdge) (K : Raw) (w w' : Fin 2) :=
      sourceBilinearSymbol ![jetBlackLabel w,jetWhiteLabel w']
        (bilinear e K ![jetBlackLabel w,jetWhiteLabel w']) 0 / ζ
    SourceRGRawTranslates p t (sourceLocal (physicalT2ShiftEdge t e) (read (physicalT2ShiftEdge t e) L))
      (sourceLocal e (read e K)) := by
  intro read
  apply physicalT2_liftBilinear_translate
  intro a m x
  unfold sourceBilinearAlternating jetKernelOneStepAlternating
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  let b : Fin 2 → Fin 4 := a ∘ π
  let j : Fin 2 → JetMultiIndex := m ∘ π
  let y : Fin 2 → Pt := x ∘ π
  let phase := renormalizedLatticeCharacter (jetWordMomentum p (fun i => (a i,m i))) t
  change (Equiv.Perm.sign π : ℂ) *
      (if (b 0).val % 2 = 0 ∧ (b 1).val % 2 = 1 ∧ j = (fun _ => JetMultiIndex.zero) ∧ y = 0
        then 2 * read (physicalT2ShiftEdge t e) L (infraredLabelFlavor (b 0)) (infraredLabelFlavor (b 1))
        else 0) =
    ((Equiv.Perm.sign π : ℂ) *
      (if (b 0).val % 2 = 0 ∧ (b 1).val % 2 = 1 ∧ j = (fun _ => JetMultiIndex.zero) ∧ y = 0
        then 2 * read e K (infraredLabelFlavor (b 0)) (infraredLabelFlavor (b 1)) else 0)) * phase
  split_ifs with hColor
  · have hb : ![jetBlackLabel (infraredLabelFlavor (b 0)),
        jetWhiteLabel (infraredLabelFlavor (b 1))] = b := by
      funext i
      fin_cases i
      · apply Fin.ext
        change 2 * ((b 0).val / 2) = (b 0).val
        have h := hColor.1
        omega
      · apply Fin.ext
        change 2 * ((b 1).val / 2) + 1 = (b 1).val
        have h := hColor.2.1
        omega
    have hp : jetWordMomentum p (fun i => (b i,JetMultiIndex.zero)) =
        jetWordMomentum p (fun i => (a i,m i)) := by
      exact (physicalT2_bilinearCharacter_jets p b (fun _ => JetMultiIndex.zero) j).trans
        (jetWordMomentum_comp p (fun i => (a i,m i)) π)
    dsimp only [read,phase]
    rw [hb, physicalT2_symbol_translate h, hp]
    ring
  · simp

/-- The second prepared source input retains covariance under common
translation. The localized singleton and sampled remainder carry
the same phase, and higher source orders are only field-normalized. -/
theorem physicalT2_secondInput_covariant
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (R : PosWord → Raw) :
    let C := physicalKernelChart A false
    let u := PhysicalT2BulkHistory.state A V
    let carry := C.measuredSource u R (fun _ _ _ => 0)
    let U j := C.sourceInput (u j) (carry j).1 (carry j).2
    PhysicalT2SourceCovariant C.p (U 0) → PhysicalT2SourceCovariant C.p (U 1) := by
  intro C u carry U hU t e
  let g := C.pair (u 0).1
  let W := orderedField g (U 0)
  let ζ := 1 + KernelChart.z (u 1).1
  have hW := hU.orderedField g t e
  cases e with
  | nil =>
    intro n a x
    exact (C.input (u 1).1 (u 1).2).translate n a x t
  | cons e es =>
    cases es with
    | nil =>
      let e' := physicalT2ShiftEdge t e
      change SourceRGRawTranslates C.p t (W [e']) (W [e]) at hW
      have hRem := physicalT2_rawNormalize_translate (physicalT2_sourceR_translate C 1 (e := e) hW) ζ
      have hLoc := physicalT2_sourceLocal_translate (e := e) hW ζ
      intro n a x
      change sourceRGRawAdd (sourceRGRawNormalize ζ (C.sourceR 1 e' (W [e'])))
        (sourceLocal e' (fun w w' => C.sourceRead (u 0).1 (U 0) e' ![jetBlackLabel w,jetWhiteLabel w'] / ζ))
        n a (fun i => x i+t) = _
      change _ = sourceRGRawAdd (sourceRGRawNormalize ζ (C.sourceR 1 e (W [e])))
        (sourceLocal e (fun w w' => C.sourceRead (u 0).1 (U 0) e ![jetBlackLabel w,jetWhiteLabel w'] / ζ))
        n a x * _
      unfold sourceRGRawAdd
      have hLoc' := hLoc n a x
      change sourceLocal e' (fun w w' => C.sourceRead (u 0).1 (U 0) e'
        ![jetBlackLabel w,jetWhiteLabel w'] / ζ) n a (fun i => x i+t) =
        sourceLocal e (fun w w' => C.sourceRead (u 0).1 (U 0) e
          ![jetBlackLabel w,jetWhiteLabel w'] / ζ) n a x * _ at hLoc'
      rw [hRem n a x,hLoc',add_mul]
    | cons b bs =>
      intro n a x
      simpa only [U, carry, KernelChart.measuredSource, List.map_cons, KernelChart.sourceNext,
        KernelChart.sourceInput, List.cons_ne_nil, and_false, ite_false, sourceRGRawAdd, add_zero]
        using physicalT2_rawNormalize_translate hW ζ n a x

end TiltedIsing.Impl.RG.Packet3
