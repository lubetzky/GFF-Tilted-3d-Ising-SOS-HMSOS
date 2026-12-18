-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOrderedFieldTests
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumMajorant
import Mathlib.Tactic

/-! # Fixed-word joint position and ordered-root summability -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

/-- At a fixed degree and jet word, the fixed-mark weight uniformly dominates
a positive constant. Joint summability therefore survives both the restriction
to those labels and the removal of the weight. -/
theorem sourceRGFixedMark_jointPositions_summable_of_weightedRoots
    {I : Type*} {m n : ℕ} (e : Fin m → CoefficientRgEdge) (hn : 2 ≤ n)
    (α : Fin n → JetLeg) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (f : SourceRGFixedMarkWord → I → ℂ)
    (h : Summable fun z : SourceRGFixedMarkWord × I =>
      sourceRGFixedMarkWordWeight κ ρ s e z.1 * ‖f z.1 z.2‖) :
    Summable fun z : (Fin n → Pt) × I =>
      ‖f ⟨⟨n, hn⟩, fun i => (α i, z.1 i)⟩ z.2‖ := by
  let pack (x : Fin n → Pt) : SourceRGFixedMarkWord := ⟨⟨n, hn⟩, fun i => (α i, x i)⟩
  let embed (z : (Fin n → Pt) × I) : SourceRGFixedMarkWord × I := (pack z.1, z.2)
  have hinj : Function.Injective embed := by
    intro x y hxy
    refine Prod.ext ?_ (congrArg (fun z : SourceRGFixedMarkWord × I => z.2) hxy)
    have hpack := congrArg Prod.fst hxy
    have hword := eq_of_heq (Sigma.mk.inj_iff.mp hpack).2
    exact funext fun i => congrArg Prod.snd (congrFun hword i)
  let C := ρ ^ n * s ^ ((n : ℝ) / 2 - 1) * s ^ jetWordOrder α / (n.factorial : ℝ)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hle (x : Fin n → Pt) : C ≤ sourceRGFixedMarkWordWeight κ ρ s e (pack x) := by
    change C ≤ (ρ ^ n * s ^ ((n : ℝ) / 2 - 1) *
      (s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x e)) / (n.factorial : ℝ)
    have hw : 1 ≤ sourceRGFixedMarkOutgoingWeight κ s x e := by
      unfold sourceRGFixedMarkOutgoingWeight
      exact Real.one_le_exp_iff.mpr (mul_nonneg hκ (Real.sqrt_nonneg _))
    calc
      C = ρ ^ n * s ^ ((n : ℝ) / 2 - 1) * (s ^ jetWordOrder α * 1) / (n.factorial : ℝ) := by
        simp only [C, mul_one]
      _ ≤ _ := by gcongr
  apply (summable_mul_left_iff hC.ne').mp
  refine (h.comp_injective hinj).of_nonneg_of_le (fun _ => by positivity) ?_
  intro z
  exact mul_le_mul_of_nonneg_right (hle z.1) (norm_nonneg _)

/-- One untested joint absolute mass provides both summability clauses of the
ordered field comparison for any adapted product test. -/
theorem orderedFieldRoot_testMass_of_jointPositions
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (e : SourceWord) {n : ℕ} (α : Fin n → JetLeg) (φ : JetLowFamily Real.pi n)
    (h : Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot g U e z.2 n α z.1‖) :
    (∀ x, Summable fun i => ‖orderedFieldRoot g U e i n α x‖) ∧
      Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
        ‖orderedFieldRoot g U e z.2 n α z.1 * ∏ t, φ.jetValue t (α t) (z.1 t)‖ := by
  let M (t : Fin n) :=
    ∫ q, ‖((φ t (α t).1).jet (α t).2).density q‖ ∂((φ t (α t).1).jet (α t).2).spectralMeasure
  refine ⟨h.prod_factor, (h.mul_right (∏ t, M t)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_⟩
  intro z
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => JetLowFunction.norm_value_le _ _))
    (norm_nonneg _)

/-- Add the actual carry to the contracted roots and remove the nonzero
field normalization at one fixed output degree. -/
theorem orderedFieldRoot_jointPositions_of_contractedWeightedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {m n : ℕ} (e : Fin m → CoefficientRgEdge) (hn : 2 ≤ n) (α : Fin n → JetLeg)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    let l := List.ofFn e
    let I := JetKernelOneStepCanonicalSelfIndex ⊕ (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2))
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U l z.1 z.2.1 z.2.2‖) →
    (Summable fun z : SourceRGFixedMarkWord × I =>
      sourceRGFixedMarkWordWeight κ ρ (s / 2) e z.1 *
        ‖ζ⁻¹ ^ (z.1.1.val / 2) * orderedFieldRoot g U l (.inr z.2) z.1.1.val
          (fun k => (z.1.2 k).1) (fun k => (z.1.2 k).2)‖) →
    Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot g U l z.2 n α z.1‖ := by
  intro l I hCarry hContract
  let X := Fin n → Pt
  have hC := sourceRGRawFixedDegree_anchoredMass_of_discMass hρ hs hs₁ (U l) hCarry n
  let eC (x : X) : Fin n → JetLeg × Pt := fun i => (α i, x i)
  have hEC : Function.Injective eC :=
    fun _ _ h => funext fun i => congrArg Prod.snd (congrFun h i)
  have hArea (x : X) : (s ^ 2)⁻¹ ≤ sourceAnchoredAreaWeight κ s 0 x := by
    unfold sourceAnchoredAreaWeight jetPositionWeight
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  have hCarry' : Summable fun x : X => ‖U l n α x‖ := by
    apply (summable_mul_left_iff (inv_ne_zero (pow_ne_zero _ hs.ne'))).mp
    refine (hC.comp_injective hEC).of_nonneg_of_le (fun _ => by positivity) ?_
    intro x
    exact mul_le_mul_of_nonneg_right (hArea x) (norm_nonneg _)
  have hContract' : Summable fun z : X × I => ‖orderedFieldRoot g U l (.inr z.2) n α z.1‖ := by
    have h := sourceRGFixedMark_jointPositions_summable_of_weightedRoots e hn α hκ hρ (half_pos hs)
      (fun z i => ζ⁻¹ ^ (z.1.val / 2) * orderedFieldRoot g U l (.inr i) z.1.val
        (fun k => (z.2 k).1) (fun k => (z.2 k).2)) hContract
    have hcoeff : ‖ζ⁻¹ ^ (n / 2)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
    apply (summable_mul_left_iff hcoeff).mp
    refine h.congr fun z => ?_
    change ‖ζ⁻¹ ^ (n / 2) * orderedFieldRoot g U l (.inr z.2) n α z.1‖ =
      ‖ζ⁻¹ ^ (n / 2)‖ * ‖orderedFieldRoot g U l (.inr z.2) n α z.1‖
    exact norm_mul _ _
  let F : (X × Unit) ⊕ (X × I) → ℝ :=
    Sum.elim (fun z => ‖U l n α z.1‖) (fun z => ‖orderedFieldRoot g U l (.inr z.2) n α z.1‖)
  have hF : Summable F := Summable.sum F
    (hCarry'.comp_injective (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))) hContract'
  let E := Equiv.prodSumDistrib X Unit I
  exact (hF.comp_injective E.injective).congr (by rintro ⟨z, _ | _⟩ <;> rfl)

/-- The ordered-field comparison from a single joint weighted root mass for
each of its two incoming families. -/
theorem p8YOrderedField_tested_eq_of_weightedRoots
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hκ : 0 ≤ κ) (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (hn : 2 ≤ n) (he : Even n)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t a, ∀ᵐ p ∂(φ t a).spectralMeasure, p ∈ jetAdaptedLowRegion T.native (j+1)) :
    let g := sourceRGPairing T.native T.shells j
    let U := (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared j
    let V : SourceWord → Raw := fun l n α x => T.signedLatticeReadout j n α x l.get
    let l := List.ofFn e
    (∀ W ∈ ({U,V} : Set (SourceWord → Raw)),
      Summable fun z : SourceRGFixedMarkWord × OrderedFieldRoot =>
        sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell j / 2) e z.1 *
          ‖orderedFieldRoot g W l z.2 z.1.1 (fun i => (z.1.2 i).1) (fun i => (z.1.2 i).2)‖) →
    (∑ α, ∑' x, orderedField g U l n α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, orderedField g V l n α x * ∏ t, φ.jetValue t (α t) (x t) := by
  intro g U V l hMass
  have hScale : 0 < infraredScale T.native.shell j / 2 :=
    half_pos (div_pos T.native.shell.dStar.property (by positivity))
  have hJoint (W) (hW : W ∈ ({U,V} : Set (SourceWord → Raw))) (α : Fin n → JetLeg) :=
    orderedFieldRoot_testMass_of_jointPositions g W l α φ
      (sourceRGFixedMark_jointPositions_summable_of_weightedRoots e hn α hκ hρ hScale
        (fun z i => orderedFieldRoot g W l i z.1.1 (fun k => (z.2 k).1) (fun k => (z.2 k).2))
        (hMass W hW))
  exact p8YOrderedField_tested_eq_of_colorInvariant_and_rootMass T j H hs hρ hI hK hV
    e hn he φ hφ (fun W hW α => (hJoint W hW α).1) (fun W hW α => (hJoint W hW α).2)

end TiltedIsing.Impl.RG
