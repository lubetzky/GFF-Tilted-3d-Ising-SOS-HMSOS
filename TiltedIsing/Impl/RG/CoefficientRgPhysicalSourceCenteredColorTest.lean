-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorPairing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorFiber
import Mathlib.Tactic

/-! # The physical centered color term in the full Fourier test -/

public section

namespace TiltedIsing.Impl.RG

/-- For a complete marked word of length two, its masked kernel is the
two-site input in the localized Fourier pairing. The centered summand is
the actual signed centered color term times the centered test phase
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.centeredColorTerm_eq_bilinearTest
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (x : Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ)
    (U : Fin (r + 1) → SourceRGRawKernel) (k : Fin d.external → ℂ) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let i : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 0)
    let l : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 1)
    let z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) := fun j => (α j, x j)
    let w := sourceRGMarkedOccurrenceAssignment z i l 0
    let K (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput a d.mask U root
      (fun j => α ((a.words root).get j)) (y ∘ b.symm)
    let O := ∏ v ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U v
      (fun j => α ((a.words v).get j)) (fun j => (w ((a.words v).get j)).2)
    let N := jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a
    let T := Complex.exp (Complex.I *
      (sourceRGRetainedTestAngle (w ∘ sourceRetainedBlock d.pairs d.external) k : ℂ))
    K ![x i, x l] * ((N * O) * (T *
        sourceRGCenteredVertexCumulant (q := d.pairs) (n := d.external) g a z i l 0 k)) =
      T * sourceRGCenteredColorTerm g d root (b 0) (b 1) k U z := by
  classical
  intro a i l z w K O N T
  let y : Fin 2 → ℤ × ℤ := ![x i, x l]
  have hy (j : Fin 2) : y j = x ((a.words root).get (b j)) := by
    fin_cases j <;> rfl
  have hword : y ∘ b.symm = fun j => x ((a.words root).get j) := by
    funext j
    rw [Function.comp_apply, hy, b.apply_symm_apply]
  have hz : sourceRGMarkedOccurrenceAssignment z i l y = z := by
    change Function.update (Function.update z i (z i)) l
      (((Function.update z i (z i)) l).1, y 1) = z
    rw [Function.update_eq_self]
    exact Function.update_eq_self l z
  have hlabel (j : Fin (d.pairs + d.pairs + d.external)) : (w j).1 = α j := by
    unfold w sourceRGMarkedOccurrenceAssignment
    rw [sourceShellHistoryMoveSite_fst, sourceShellHistoryMoveSite_fst]
  have hp := jetKernelOneStepInputProduct_markedAssignment
    (N := d.pairs + d.pairs + d.external) a (sourceRGRawMaskedInput a d.mask U)
    z root (b 0) (b 1) y
  change jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask U)
      (sourceRGMarkedOccurrenceAssignment z i l y) =
    sourceRGRawMaskedInput a d.mask U root
      (fun j => (sourceRGMarkedOccurrenceAssignment z i l y ((a.words root).get j)).1)
      (fun j => (sourceRGMarkedOccurrenceAssignment z i l y ((a.words root).get j)).2) *
    ∏ v ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U v
      (fun j => (w ((a.words v).get j)).1) (fun j => (w ((a.words v).get j)).2) at hp
  rw [hz] at hp
  simp only [hlabel] at hp
  have hprod : jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask U) z =
      K y * O :=
    hp.trans (congrArg (fun v : Fin (a.words root).length → ℤ × ℤ =>
      sourceRGRawMaskedInput a d.mask U root (fun j => α ((a.words root).get j)) v * O)
      hword).symm
  let Q := sourceRGCenteredVertexCumulant (q := d.pairs) (n := d.external) g a z i l 0 k
  change K y * ((N * O) * (T * Q)) =
    T * (N * (Q * jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask U) z))
  calc
    _ = T * (N * (Q * (K y * O))) := by ac_rfl
    _ = _ := congrArg (fun v : ℂ => T * (N * (Q * v))) hprod.symm

/-- After summing all positions at fixed labels in a two-leg marked color,
the localized Wick test is the sum of the actual centered color terms
with their centered phases. Both convergence inputs concern the original
Wick test, evaluated over all positions and over the coordinates with
the two marked positions at the source (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearTest_tsum_eq_centeredColorTerm_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (hi : (α ((d.family.words root).get (b 0))).1.val % 2 = 0)
    (hl : (α ((d.family.words root).get (b 1))).1.val % 2 ≠ 0)
    (hm : d.mask root (fun j => α ((d.family.words root).get j)))
    (U : Fin (r + 1) → SourceRGRawKernel) (k : Fin d.external → ℂ) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let i : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 0)
    let l : Fin (d.pairs + d.pairs + d.external) := (a.words root).get (b 1)
    let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
    let z (x : X) := fun j => (α j, x j)
    let w (x : X) := sourceRGMarkedOccurrenceAssignment (z x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let K (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput a d.mask U root
      (fun j => α ((a.words root).get j)) (y ∘ b.symm)
    let J (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a *
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput a d.mask U u
          (fun j => α ((a.words u).get j)) (fun j => (v ((a.words u).get j)).2)
    let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock d.pairs d.external) k : ℂ))
    let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a (fun f j => g.value
        (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
    Summable K →
    (Summable fun x => ‖K (P x) * (J (w x) * (T (z x) * V (z x)))‖) →
    (Summable fun x : {x : X // P x = 0} => ‖J (w x) * (T (z x) * V (z x))‖) →
    (∑' x, (K (P x) - sourceBilinearLocal K (P x)) * (J (w x) * (T (z x) * V (z x)))) =
      ∑' x, T (w x) * sourceRGCenteredColorTerm g d root (b 0) (b 1) k U (z x) := by
  intro a i l X z w P K J T V hK hF h₀
  obtain ⟨hbi, hwi⟩ := d.markedSlots_exclude_oppositeBlocks root
    (fun j => α ((d.family.words root).get j)) hm (b 0) (b 1) hi hl
  have h := sourceRGMarkedBilinear_fullPairing_eq_centered_of_summable
    (q := d.pairs) (n := d.external) g a i l α hi hl hbi hwi k J K hK hF h₀
  refine h.trans (tsum_congr ?_)
  intro x
  exact d.centeredColorTerm_eq_bilinearTest g root b α x U k

end TiltedIsing.Impl.RG
