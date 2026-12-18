-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingPrefix
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedSelections
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
import Mathlib.Tactic

/-! # Signed Taylor rows for principal and long retained lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG Lozenge MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Which signed common-lift contribution is being read. -/
inductive HmsosSampledShellWindingPart
  | principal
  | long

/-- On a complete retained datum, evaluate the marked Taylor child on
its pre-image position and the tree on its post-image position. The
residual determinant changes only in the principal contribution.
The covariance factors are kept in physical units in this readout
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_windingTaylorHistory
    [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (k : ℕ) (cGram : ℝ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let pins := Finset.univ.image owner
    let root := owner 0
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let X := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    HmsosSampledShellWindingPart → X → Image → ℂ :=
  fun part z δ =>
    let pins := Finset.univ.image owner
    let s := infraredScale D.shell k
    let τleg (a : JetLeg) :=
      if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let U (i : Fin (r + 1)) :=
      let t (j : Fin (d.family.words i).length) := z ((d.family.words i).get j)
      let β i' := (t i').1
      let x i' := (t i').2 - (δ.val i).val
      let F := {j : Fin (m + 1) // owner j = i}
      let label := (Fintype.equivFin F).symm
      ((d.family.words i).length.factorial : ℂ)⁻¹ *
        (∏ j, (τleg (β j)) (x j)) *
          sourceRGMixedRunningChild D g H V w k (d.mask i) β x (fun j => e (label j).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D (g k)).value l v
    let J := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (cGram * s)
    let Z (i : Fin (d.pairs + d.pairs)) := z (Fin.castAdd d.external i)
    let C := jetKernelOneStepCovariance J (fun i => ((Z i).1, ((Z i).2 : Q[Γ])))
    let C₀ := jetKernelOneStepCovariance G Z
    let I (M : Matrix (Fin d.pairs) (Fin d.pairs) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
    let jet := jetWordOrder (Prod.fst ∘ Z)
    let factor := (((r + 1).factorial : ℂ)⁻¹ * (((cGram * s : ℝ) : ℂ) ^ d.pairs)) *
      ((s : ℂ) ^ jet * sourceRGWickHistorySign d.family h)
    let eval := factor * (∏ i, U i) * contractionCovarianceProduct C₀ h.2.val
    match part with
    | .principal => if δ.val = 0 then eval * (I C - I C₀) else 0
    | .long => if ∃ i ∈ pins, δ.val i ≠ 0 then eval * I C else 0

/-- Exterior-average the signed coefficients on the actual retained word.
An omitted complete input contributes zero before the Wick history is
formed. The outgoing field multiplier is the causal ratio on the
same physical shell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_windingTaylorCoefficient
    [LinearOrder FieldOccurrence]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) (cGram : ℝ)
    (part : HmsosSampledShellWindingPart) {d m : ℕ}
    (e : Fin (m + 1) → CoefficientRgEdge)
    (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  (H.normalization j)⁻¹ ^ (q.1.val + 1) *
    hmsosSampledShell_alternatingAbsoluteRow Γ (fun q =>
      ∑' t : JetKernelOneStepColorDatum (r + 1),
        if ∀ i, t.degree i + 2 ≤ 2 * d then
          ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
            ∑ owner : Fin (m + 1) → Fin (r + 1),
              let out (z : Fin (t.pairs + t.pairs + t.external) → JetLeg × (ℤ × ℤ)) :=
                hmsosSampledShell_outputWord Γ (d := d) (fun i : Fin t.external =>
                  let u := z (Fin.natAdd (t.pairs + t.pairs) i)
                  (u.1, (u.2 : Q[Γ])))
              let Z := {z // out z = some q}
              let pins := Finset.univ.image owner
              let root := owner 0
              let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
              let mult := (∏ i : Fin (r + 1), ((Fintype.card {v : Fin (m + 1) // owner v = i}).factorial : ℂ)) /
                ((m + 1).factorial : ℂ)
              mult * ∑' z : Z × Image, hmsosSampledShell_windingTaylorHistory Γ D g H V w τ j cGram
                t h e owner part z.1.val z.2
        else 0) q

/-- The common-lift readout needed for the retained principal and long
prefixes, on an arbitrary certified member. The two component
equalities refer to the same retained slots, physical field ratio
and positive-source allocation in both winding classes. -/
@[expose] def HmsosSampledFiniteMixedRetainedCommonLiftAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (w : LiquidHoneycombWeights)
    (hw : w ∈ W.weights) (T : RGTorusShape) (y : Fin 3 → ℂ) (j : ℕ) {d : ℕ}
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (principal long : ℕ → HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice T) d → ℂ) : Prop :=
  let C := h.data
  let Q := B.bulk β hlarge hβ ξ hξ w hw
  letI := Q.ord
  let D := Q.cutoff
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
  let cg := max C.data.C.cΓ C.wideCalc.cΓ
  let coef := hmsosSampledShell_windingTaylorCoefficient Γ D Q.matched.normalizedShells
    Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel τ j cg
  let read (part : HmsosSampledShellWindingPart) (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :=
    ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) * coef part (Subtype.val ∘ e) r q
  (∀ r q, principal r q = read .principal r q) ∧
    ∀ r q, long r q = read .long r q

/-- A one-shell winding count at the incoming scale supplies the
successor prefix with decay exponent three quarters. The remaining
amplitude factor is the packed fixed-source mass. -/
theorem hmsosSampledShell_windingPrefix_le_dyadic_of_countedTaylor
    {Q E : Type*} [Fintype Q] [Fintype E]
    (D : InfraredShellData) (j : ℕ) {N c : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c)
    (W : Q → ℝ) (hW : ∀ q, 0 < W q) (a : E → ℂ)
    {u θ Λ b R₀ radius K cap : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ)
    (hb : 0 ≤ b) (hR : 0 < R₀) (hr : 0 ≤ radius) (hPack : (Fintype.card E : ℝ) * radius ≤ R₀ / 2)
    (hK : 0 ≤ K) (hcap : 0 ≤ cap) (hSmall : Λ * (u + θ * b) ≤ 1 / 2) (ha : ∀ e, ‖a e‖ ≤ radius)
    (hMarked : infraredScale D j * b ≤ cap * dyadicWeight (3 / 4) j)
    (row : ℕ → Q → ℂ) (coef : (m : ℕ) → (Fin m → E) → ℕ → Q → ℂ)
    (hCommonLift : ∀ r q, row r q =
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, a (e i)) * coef (m + 1) e r q)
    (hCount : ∀ r m (e : Fin (m + 1) → E), (∑ q, W q * ‖coef (m + 1) e r q‖) ≤
      (K * Real.exp (-c * Real.sqrt (N * infraredScale D j)) * infraredScale D j) *
        (sampledOmitted_countedArityFactor (r + 1) Λ *
          sourceRGFixedMarkAllocationRow θ u (fun k => b / R₀ ^ k) (r + 1) (m + 1))) :
    ∀ R : ℕ, (∑ r ∈ Finset.range R, ∑ q, W q * ‖row r q‖) ≤
      (6 * K * cap * Real.exp ((3 / 4 : ℝ) * Real.log 2)) *
        dyadicSourceTerm (3 / 4) c (N * D.dStar.val) (j + 1) := by
  let s := infraredScale D j
  let rate := Real.exp (-c * Real.sqrt (N * s))
  let ε := K * rate * s
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg hK (Real.exp_nonneg _)) hs
  have h := hmsosSampledShell_windingPrefix_le_of_commonLift_and_countedTaylor
    W hW a hu hθ hΛ hb hR hr hPack hε hSmall ha row coef hCommonLift hCount
  intro R
  calc
    _ ≤ ε * (6 * b) := h R
    _ = (6 * K * rate) * (s * b) := by dsimp only [ε]; ring
    _ ≤ (6 * K * rate) * (cap * dyadicWeight (3 / 4) j) :=
      mul_le_mul_of_nonneg_left hMarked (mul_nonneg (mul_nonneg (by norm_num) hK) (Real.exp_nonneg _))
    _ = 6 * K * cap * (dyadicWeight (3 / 4) j * rate) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hmsosSampledShell_windingRate_le_successor D j hN hc)
      (mul_nonneg (mul_nonneg (by norm_num) hK) hcap)).trans_eq (by ring)

end TiltedIsing.Impl.Transfer

end
