-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractedJetOutput
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedOutputFieldNorm
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import Mathlib.Tactic

/-! # Half-scale estimate for the two-contracted color sector -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The canonical masked inputs meet the rescaled contracted history
mass estimate at the original physical area. This estimate also applies
to the contracted part of the one-retained subtraction
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.contractedBilinear_rescaledMass_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (first second : Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let q := d.pairs
    let n := d.external
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let K := sourceRGRawMaskedInput a d.mask U
    let K' (v : Fin (r + 1)) (α : Fin (a.words v).length → JetLeg)
        (x : Fin (a.words v).length → ℤ × ℤ) :=
      (s : ℂ) ^ jetWordOrder α * K v α x
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get first)
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get second)
    let mass (u : Z × H) :=
      (s ^ 2)⁻¹ * (jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ)
        (fun v => (u.1 (sourceRetainedBlock q n v)).2)) *
        ‖sourceRGContractedHistoryDifference g' a u.2 u.1 black white 0‖) *
        ‖jetKernelOneStepInputProduct a K' u.1‖
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let bound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    Summable mass ∧ (∑' u, mass u) ≤ bound * N root := by
  classical
  intro a q n Z H Y g' hrow K K' black white mass count bound
  have hK (v : Fin (r + 1)) (hv : v ≠ root) (α : Fin (a.words v).length → JetLeg)
      (x : Fin (a.words v).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖K' v α (fun f => x f + t)‖ = ‖K' v α x‖ := by
    by_cases hmask : d.mask v α
    · simpa only [K', K, sourceRGRawMaskedInput, ite_eq_left hmask, norm_mul] using
        congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·) (hInputs.ordinaryTranslation v hv α x t)
    · simp [K', K, sourceRGRawMaskedInput, hmask]
  obtain ⟨G, hG⟩ := S.exists_rescaledGramControl hR hD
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
  have hMass := sourceRGContractedHistories_physicalMass_of_rows
    S.sourceRescaledTreeRows G le_rfl hC hb a root pivot first second hR hL hRL hG K' hK N
    hrow hOrd hMark'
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
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (Finset.prod_nonneg hOne)) (pow_nonneg (mul_nonneg (le_max_of_le_left hC) S.scale_pos.le) _)))

set_option backward.isDefEq.respectTransparency false in
/-- For the two-contracted sector of a canonical color datum, the
rescaled marked row and the masked endpoint norms bound the original
signed subtraction in the normalized half-scale norm. The representative
acts on all bounded retained tests before antisymmetrization
(eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.contractedBilinear_halfScale_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ C b ρ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hC : 0 ≤ C) (hb : 0 < b) (hρ : 0 ≤ ρ)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : S.HasDisplacementBound R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (first second : Fin (d.family.words root).length) (i l : Fin d.pairs)
    (hf : (d.family.words root).get first = sourceBlackBlock d.pairs d.external i)
    (hl : (d.family.words root).get second = sourceWhiteBlock d.pairs d.external l)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ) (ζ : ℂ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let q := d.pairs
    let n := d.external
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let Y (v : Fin (r + 1)) := {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
      (y (pivot v)).2 = 0}
    let g' := sourceRGRescaledPairing g s
    (∀ (h : H) (y : (v : Fin (r + 1)) → Y v) (v : {v : Fin (r + 1) // v ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g' κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let K := sourceRGRawMaskedInput a d.mask U
    let first' := sourceBlackBlock q n i
    let second' := sourceWhiteBlock q n l
    let moved (z : Z) := Function.update z first' ((z first').1, (0 : ℤ × ℤ))
    let centered (z : Z) := Function.update (moved z) second' ((moved z second').1, (0 : ℤ × ℤ))
    let sites (z : Z) (v : Fin n) := (z (sourceRetainedBlock q n v)).2
    let jet (u : Z × H) (v : Fin n) := (u.1 (sourceRetainedBlock q n v)).1
    let value (u : Z × H) (z : Z) :=
      sourceRGWickHistorySign a u.2 * (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a K u.1 *
        sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val
          (fun k v => g.value (z (sourceBlackBlock q n k)) (z (sourceWhiteBlock q n v)))
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {f : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex f = v}))
    let bound := count * ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) *
      (∏ v ∈ Finset.univ.erase root, N v) * (max C c₁ * s) ^ r))
    ∃ W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let c : ℝ := ((r + 1).factorial : ℝ)⁻¹ *
        (n.factorial : ℝ) / (∏ v, ((a.words v).length.factorial : ℝ))
       let raw (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
         ((s ^ 2 : ℝ) : ℂ) * ((c : ℂ) * jetKernelOneStepAlternating W α x)
       let out (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
         (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
           (s / 2) ^ jetWordOrder u.1 *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
       Summable out ∧
         (∑' u, out u) ≤ (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
           (((r + 1).factorial : ℝ)⁻¹ / (∏ v, ((a.words v).length.factorial : ℝ))) *
           (bound * N root)) ∧
      ∀ (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ) {B : ℝ},
        0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
        HasSum (fun x => W α x * test x)
          (∑' u : {u : Z × H // jet u = α},
            (value u.val u.val.1 - value u.val (centered u.val.1)) * test (sites u.val.1)) := by
  classical
  intro a q n Z H Y g' hrow K first' second' moved centered sites jet value count bound
  have hMass := d.contractedBilinear_rescaledMass_of_rows S hC hb hR hL hRL hD root pivot
    first second U N hInputs hrow
  dsimp only at hMass
  rw [hf, hl] at hMass
  obtain ⟨W, ⟨hW, hbound⟩, hTest⟩ :=
    sourceRGContractedHistory_jetOutput_of_rescaledMass g a i l κ s S.kappa_nonneg S.scale_pos
      K (sourceRGWickHistorySign a) (norm_sourceRGWickHistorySign a) hMass.1
  refine ⟨W, ?_, hTest⟩
  obtain ⟨hOut, hOutLe⟩ :=
    sourceRGRetainedOutput_anchoredHalfScaleMass_of_summable a W S.kappa_nonneg S.scale_pos hρ ζ hW
  refine ⟨hOut, hOutLe.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hbound.trans hMass.2) (by positivity)

end TiltedIsing.Impl.RG
