-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningContact
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeMass
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredColumns
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePinnedTest
import Mathlib.Tactic

/-! # Absolute Wick summation for the centered marked columns -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- The absolute sum of the centered incoming columns has finite anchored
mass at each complete degree. At a nonzero tuple only its own coordinate
can contribute. The subtraction at the zero tuple is handled by the
absolute row sum at the same degree (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawCenteredColumns_anchoredMass_summable_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) :
    let X := Fin (2 * k + 2) → ℤ × ℤ
    let C (x : X) (i : SourceRGRawSourceIndex) :=
      v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i)
        (2 * k + 2) α x
    (∀ x, Summable (fun i => ‖C x i‖)) ∧
      Summable (fun x => sourceAnchoredAreaWeight κ s 0 x * ∑' i, ‖C x i‖) := by
  intro X C
  have hC (x : X) := sourceRGRawMarginalRemainder_eq_centeredColumns_of_weightedCoordinates
    hκ hρ hs U v hv k α x
  refine ⟨fun x => (hC x).1, ?_⟩
  let A (x : X) := sourceAnchoredAreaWeight κ s 0 x
  let M (x : X) := A x * ∑' i, ‖C x i‖
  have hoff (x : X) (hx : x ≠ 0) : M x = A x * ‖U (2 * k + 2) α x‖ := by
    have hsub : ¬(2 * k + 2 = 2 ∧ jetWordOrder α = 0 ∧ x = 0) :=
      fun h => hx h.2.2
    have hzero (i : SourceRGRawSourceIndex) (hi : i ≠ ⟨k, α, x⟩) : C x i = 0 := by
      simp only [C, sourceRGRawMarginalRemainder, ite_eq_right hsub, sub_zero,
        sourceRGRawWeightedCoordinateKernel_apply_even, ite_eq_right hi, mul_zero]
    have he : C x ⟨k, α, x⟩ = U (2 * k + 2) α x := by
      have h := (hC x).2
      change sourceRGRawMarginalRemainder U (2 * k + 2) α x = ∑' i, C x i at h
      rw [tsum_eq_single _ hzero, sourceRGRawMarginalRemainder,
        ite_eq_right hsub, sub_zero] at h
      exact h.symm
    rw [show M x = A x * ∑' i, ‖C x i‖ from rfl,
      tsum_eq_single ⟨k, α, x⟩ (fun i hi => by rw [hzero i hi, norm_zero]), he]
  have hs₁ : Summable (fun x => if x = 0 then (0 : ℝ) else M x) := by
    have h := sourceRGRawRow_anchoredMass_summable_of_weightedCoordinates hρ hs U v hv k α
    have hA x : 0 ≤ A x := by unfold A sourceAnchoredAreaWeight jetPositionWeight; positivity
    refine h.of_nonneg_of_le (fun x => ?_) (fun x => ?_)
    · split
      · exact le_rfl
      · exact mul_nonneg (hA x) (tsum_nonneg (fun _ => norm_nonneg _))
    · by_cases hx : x = 0
      · rw [ite_eq_left hx]
        exact mul_nonneg (hA x) (norm_nonneg _)
      · rw [ite_eq_right hx, hoff x hx]
  have hs₂ : Summable (fun x : X => if x = 0 then M 0 else 0) :=
    summable_of_ne_finset_zero (s := {0})
      (fun x hx => ite_eq_right (fun he => hx (Finset.mem_singleton.mpr he)))
  change Summable M
  exact (hs₁.add hs₂).congr (fun x => by by_cases hx : x = 0 <;> simp [hx])

/-- Absolute summation in the marked expansion index and all Wick
positions follows from the BBF majorant with the sum of the absolute
columns in the marked slot. The output area stays anchored at the
source throughout the exchange (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarkedExpansion_jointMass_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (K : Fin (r + 1) → SourceRGRawKernel) {I : Type*} (U : I → SourceRGRawKernel) :
    let a := d.family
    let B (α : Fin (a.words root).length → JetLeg) (x : Fin (a.words root).length → ℤ × ℤ) :=
      ∑' i, ‖U i (a.words root).length α x‖
    let A := sourceRGRawMaskedInput a d.mask K
    (∀ α x, Summable (fun i => ‖U i (a.words root).length α x‖)) →
    (∀ i, i ≠ root → ∀ α x t, ‖A i α (fun j => x j + t)‖ = ‖A i α x‖) →
    (∀ i, i ≠ root → Summable fun y :
      {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖A i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) →
    Summable (fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) * B (fun j => (y j).1) (fun j => (y j).2)) →
    let X := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let C (y : X) := jetKernelOneStepCovariance g.value (fun j => y (Fin.castAdd d.external j))
    let F (y : X) (i : I) :=
      jetKernelOneStepInputProduct a
        (sourceRGRawMaskedInput a d.mask (Function.update K root (U i))) y *
        renormalizedVertexCumulant a (C y)
    Summable (fun z : X × I =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (z.1 (Fin.natAdd (d.pairs + d.pairs) j)).2) *
        ‖F z.1 z.2‖) := by
  intro a B A hU hA hOrd hMark X C F
  let P (y : X) := sourceAnchoredAreaWeight κ s 0
    (fun j => (y (Fin.natAdd (d.pairs + d.pairs) j : Fin (d.pairs + d.pairs + d.external))).2)
  let e (y : X) (i : Fin (r + 1)) := fun j : Fin (a.words i).length => (y ((a.words i).get j)).1
  let x (y : X) (i : Fin (r + 1)) := fun j : Fin (a.words i).length => (y ((a.words i).get j)).2
  let J (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (u : Fin (a.words i).length → ℤ × ℤ) : ℂ :=
    if h : i = root then (B (h ▸ α) (h ▸ u) : ℂ) else A i α u
  have hroot α u : J root α u = (B α u : ℂ) := by simp [J]
  have hord i (hi : i ≠ root) α u : J i α u = A i α u := dite_eq_right hi
  have hB (α) (u) : 0 ≤ B α u := tsum_nonneg fun _ => norm_nonneg _
  have hMark' : Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖J root (fun j => (y j).1) (fun j => (y j).2)‖ := by
    simpa only [hroot, Complex.norm_real, fun α u => Real.norm_of_nonneg (hB α u)] using hMark
  let R := Real.sqrt (cΓ * s)
  have hS := sourceRGCompleteMajorant_summable_of_shellControl G hs₁ a J root pivot
    (fun i hi α u t => by simp only [hord i hi]; exact hA i hi α u t)
    (fun i hi => by simpa only [hord i hi] using hOrd i hi) hMark'
  have hp (y : X) : 0 ≤ P y := by
    unfold P sourceAnchoredAreaWeight jetPositionWeight
    positivity
  let Q (y : X) := P y * (∏ i ∈ Finset.univ.erase root, ‖A i (e y i) (x y i)‖)
  have hQ (y : X) : 0 ≤ Q y := mul_nonneg (hp y)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  let _ := G.normedGroup
  let _ := G.innerSpace
  have hw (y : X) : ‖renormalizedVertexCumulant a (C y)‖ ≤
      jetKernelOneStepWickMajorant a (C y) R := by
    exact jetKernelOneStep_cumulant_le_majorant a (fun i => (d.length i).symm ▸ d.even i) _
      (fun i => G.left (y (Fin.castAdd d.external (Fin.castAdd d.pairs i))))
      (fun i => G.right (y (Fin.castAdd d.external (Fin.natAdd d.pairs i))))
      R (Real.sqrt_nonneg _) (fun _ _ => G.gram _ _)
      (fun _ => (G.left_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (pow_le_one₀ G.scale_pos.le hs₁)))
      (fun _ => (G.right_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (pow_le_one₀ G.scale_pos.le hs₁)))
  let M (y : X) (i : I) := (Q y * jetKernelOneStepWickMajorant a (C y) R) *
    ‖U i (a.words root).length (e y root) (x y root)‖
  have hM₀ (y : X) (i : I) : 0 ≤ M y i := by
    have h := (norm_nonneg _).trans (hw y)
    exact mul_nonneg (mul_nonneg (hQ y) h) (norm_nonneg _)
  have hm (y : X) : Summable (M y) := (hU _ _).mul_left _
  have he (y : X) : (∑' i, M y i) =
      jetKernelOneStepCompleteMajorant a g.value J R
        (fun _ u => sourceAnchoredAreaWeight κ s 0 u) y := by
    simp only [M, tsum_mul_left]
    unfold jetKernelOneStepCompleteMajorant jetKernelOneStepInputProduct
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ
      (fun i => ‖J i (e y i) (x y i)‖) (Finset.mem_univ root),
      hroot, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
    have hh : ∏ i ∈ Finset.univ.erase root, ‖J i (e y i) (x y i)‖ =
        ∏ i ∈ Finset.univ.erase root, ‖A i (e y i) (x y i)‖ :=
      Finset.prod_congr rfl fun i hi => by rw [hord i (Finset.ne_of_mem_erase hi)]
    rw [hh]
    change (Q y * jetKernelOneStepWickMajorant a (C y) R) * B (e y root) (x y root) =
      P y * (B (e y root) (x y root) * ∏ i ∈ Finset.univ.erase root, ‖A i (e y i) (x y i)‖) *
        jetKernelOneStepWickMajorant a (C y) R
    unfold Q
    ring
  have hm' : Summable (fun z : X × I => M z.1 z.2) :=
    (summable_prod_of_nonneg (fun z => hM₀ z.1 z.2)).mpr
      ⟨hm, hS.congr (fun y => (he y).symm)⟩
  refine hm'.of_nonneg_of_le (fun z => mul_nonneg (hp z.1) (norm_nonneg _)) ?_
  rintro ⟨y, i⟩
  let K' := sourceRGRawMaskedInput a d.mask (Function.update K root (U i))
  have hprod : ‖jetKernelOneStepInputProduct a K' y‖ ≤
      ‖U i (a.words root).length (e y root) (x y root)‖ *
        ∏ j ∈ Finset.univ.erase root, ‖A j (e y j) (x y j)‖ := by
    unfold jetKernelOneStepInputProduct
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => ‖K' j (e y j) (x y j)‖) (Finset.mem_univ root)]
    apply mul_le_mul
    · by_cases h : d.mask root (e y root)
      · simp [K', sourceRGRawMaskedInput, h]
      · simp [K', sourceRGRawMaskedInput, h]
    · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      simp only [K', A, sourceRGRawMaskedInput, Function.update_of_ne (Finset.ne_of_mem_erase hj),
        le_refl]
    · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    · exact norm_nonneg _
  change P y * ‖jetKernelOneStepInputProduct a K' y * renormalizedVertexCumulant a (C y)‖ ≤ M y i
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hprod (hw y) (norm_nonneg _) (by positivity)) (hp y)).trans_eq ?_
  unfold M Q
  ring

private theorem sourceRGOutgoingRow_embed_injective {q n : ℕ} {I : Type*}
    (α : Fin n → JetLeg) (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun z : ((Fin n → ℤ × ℤ) × (Fin (q + q) → JetLeg × (ℤ × ℤ))) × I =>
      (jetKernelOneStepOccurrences z.1.2 (α ∘ π) (z.1.1 ∘ π), z.2)) := by
  intro z w h
  let X := (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × I
  have hl := congrArg (fun u : X => u.1) h
  have hr : z.2 = w.2 := congrArg (fun u : X => u.2) h
  refine Prod.ext ?_ hr
  apply Prod.ext
  · funext l
    have hpos := congrFun hl (Fin.natAdd (q + q) (π.symm l))
    simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
      Equiv.apply_symm_apply] at hpos
    exact congrArg Prod.snd hpos
  · funext l
    have hint := congrFun hl (Fin.castAdd n l)
    simpa only [jetKernelOneStepOccurrences, Fin.append_left] using hint

private theorem sourceRGAnchored_norm_summable
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) {X : Type*} {n : ℕ}
    (x : X → Fin n → ℤ × ℤ) (f : X → ℂ)
    (h : Summable (fun z => sourceAnchoredAreaWeight κ s 0 (x z) * ‖f z‖)) :
    Summable (fun z => ‖f z‖) := by
  refine (h.mul_left (s ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  unfold sourceAnchoredAreaWeight jetPositionWeight
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
  exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

/-- An anchored complete configuration sum controls the full outgoing
row and the marked expansion index, for each common permutation of the
retained labels and sites (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarkedExpansion_rowMass_of_jointMass
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) {q n : ℕ} {I : Type*}
    (F : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → I → ℂ)
    (h : Summable (fun z : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × I =>
      sourceAnchoredAreaWeight κ s 0 (fun j : Fin n => (z.1 (Fin.natAdd (q + q) j)).2) *
        ‖F z.1 z.2‖))
    (α : Fin n → JetLeg) (π : Equiv.Perm (Fin n)) :
    Summable (fun z : ((Fin n → ℤ × ℤ) × (Fin (q + q) → JetLeg × (ℤ × ℤ))) × I =>
      ‖F (jetKernelOneStepOccurrences z.1.2 (α ∘ π) (z.1.1 ∘ π)) z.2‖) := by
  have hAll : Summable (fun z : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × I => ‖F z.1 z.2‖) :=
    sourceRGAnchored_norm_summable hκ hs (X := (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × I)
      (n := n) (fun z j => (z.1 (Fin.natAdd (q + q) j)).2) (fun z => F z.1 z.2) h
  let e := fun z : ((Fin n → ℤ × ℤ) × (Fin (q + q) → JetLeg × (ℤ × ℤ))) × I =>
    (jetKernelOneStepOccurrences z.1.2 (α ∘ π) (z.1.1 ∘ π), z.2)
  change Summable ((fun z => ‖F z.1 z.2‖) ∘ e)
  exact hAll.comp_injective (sourceRGOutgoingRow_embed_injective (q := q) (I := I) α π)

private theorem sourceRGRawCenteredColumns_completeMass
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) (k : ℕ) :
    Summable fun y : Fin (2 * k + 2) → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun l => (y l).2) * ∑' i, ‖v i *
        sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i)
          (2 * k + 2) (fun l => (y l).1) (fun l => (y l).2)‖ := by
  let n := 2 * k + 2
  let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
  let W (z : X) := sourceAnchoredAreaWeight κ s 0 z.2 *
    ∑' i, ‖v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i)
      n z.1 z.2‖
  have hW (z : X) : 0 ≤ W z := by
    unfold W sourceAnchoredAreaWeight jetPositionWeight
    exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => norm_nonneg _))
  have h : Summable W := (summable_prod_of_nonneg hW).mpr
    ⟨fun b => (sourceRGRawCenteredColumns_anchoredMass_summable_of_weightedCoordinates
      hκ hρ hs U v hv k b).2, Summable.of_finite⟩
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => ℤ × ℤ)
  change Summable (fun y => W (e y))
  exact h.comp_injective e.injective

private theorem sourceRGFiniteSignedRows_summable {X Z P : Type*} [Fintype P]
    (F : P → X → Z → ℂ) (c : ℂ) (C : P → ℂ)
    (hF : ∀ π, Summable (fun w : X × Z => ‖F π w.1 w.2‖)) :
    Summable (fun x => ‖c * ∑ π, C π * ∑' z, F π x z‖) := by
  let M (π : P) (x : X) := ∑' z, ‖F π x z‖
  have hM (π : P) : Summable (M π) := (hF π).prod
  have hsum : Summable (fun x : X => ∑ π : P, ‖C π‖ * M π x) :=
    summable_sum (fun π _ => (hM π).mul_left ‖C π‖)
  refine (hsum.mul_left ‖c‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  apply Finset.sum_le_sum
  intro π _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((hF π).prod_factor x)) (norm_nonneg _)

/-- Absolute mass in the complete positions and marked expansion
index also bounds the signed outgoing coefficients jointly in
their sites and the same expansion index (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingContraction_summable_rows_of_jointMass
    {q n r : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) {I : Type*}
    (V : I → (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) :
    let X := Fin n → ℤ × ℤ
    let Z := Fin (q + q) → JetLeg × (ℤ × ℤ)
    let F (π : Equiv.Perm (Fin n)) (x : X) (z : Z) (i : I) :=
      jetKernelOneStepInputProduct a (V i) (jetKernelOneStepOccurrences (q := q) (n := n) z (α ∘ π) (x ∘ π)) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance (q := q) g z)
    (∀ π, Summable (fun w : (X × Z) × I => ‖F π w.1.1 w.1.2 w.2‖)) →
    Summable (fun w : X × I => ‖jetKernelOneStepAlternatingContraction (q := q) (n := n) a g (V w.2) α w.1‖) := by
  intro X Z F hF
  let e (w : (X × I) × Z) : (X × Z) × I := ((w.1.1, w.2), w.1.2)
  have he : Function.Injective e := by
    intro w w' h
    exact Prod.ext
      (Prod.ext (congrArg (fun u : (X × Z) × I => u.1.1) h)
        (congrArg (fun u : (X × Z) × I => u.2) h))
      (congrArg (fun u : (X × Z) × I => u.1.2) h)
  have h (π : Equiv.Perm (Fin n)) :
      Summable (fun w : (X × I) × Z => ‖F π w.1.1 w.2 w.1.2‖) := by
    refine ((hF π).comp_injective he).congr (fun w => ?_)
    change ‖F π (e w).1.1 (e w).1.2 (e w).2‖ = ‖F π w.1.1 w.2 w.1.2‖
    rfl
  let c : ℂ := (n.factorial : ℂ)⁻¹
  let C (π : Equiv.Perm (Fin n)) :=
    (Equiv.Perm.sign π : ℂ) * jetKernelOneStepDatumNormalization a
  let Q (π : Equiv.Perm (Fin n)) (w : X × I) (z : Z) := F π w.1 z w.2
  refine (sourceRGFiniteSignedRows_summable Q c C h).congr ?_
  intro w
  apply congrArg norm
  simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, c, C, Q, F, mul_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a centered representative, each outgoing coefficient of a
canonical datum can be contracted after expanding the marked remainder
into its weighted columns. The exchange follows from anchored input
mass on the same shell, with no extra joint summability premise
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_centeredColumns_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (K : Fin (r + 1) → SourceRGRawKernel)
    (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2)
    (α : Fin d.external → JetLeg) :
    let a := d.family
    let A := sourceRGRawMaskedInput a d.mask K
    let L (i : SourceRGRawSourceIndex) : SourceRGRawKernel := fun n b y =>
      v i * sourceRGRawMarginalRemainder (sourceRGRawWeightedCoordinateKernel κ ρ s i) n b y
    (∀ i, i ≠ root → ∀ b y t, ‖A i b (fun j => y j + t)‖ = ‖A i b y‖) →
    (∀ i, i ≠ root → Summable fun y :
      {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖A i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) →
    (Summable (fun w : (Fin d.external → ℤ × ℤ) × SourceRGRawSourceIndex =>
      ‖sourceRGRawColorContraction g (r + 1) d (Function.update K root (L w.2)) d.external α w.1‖)) ∧
    (∀ x : Fin d.external → ℤ × ℤ,
      sourceRGRawColorContraction g (r + 1) d (Function.update K root (sourceRGRawMarginalRemainder U))
        d.external α x =
      ∑' i, sourceRGRawColorContraction g (r + 1) d (Function.update K root (L i)) d.external α x) := by
  intro a A L hA hOrd
  have hdeg : ∃ k, (a.words root).length = 2 * k + 2 := by
    obtain ⟨k, hk⟩ := d.even root
    refine ⟨k - 1, ?_⟩
    rw [d.length root]
    omega
  obtain ⟨k, hk⟩ := hdeg
  have hL (n : ℕ) (hn : n = 2 * k + 2) (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      Summable (fun i => ‖L i n b y‖) := by
    subst n
    exact (sourceRGRawCenteredColumns_anchoredMass_summable_of_weightedCoordinates
      G.kappa_nonneg hρ G.scale_pos U v hv k b).1 y
  have hW (n : ℕ) (hn : n = 2 * k + 2) :
      Summable (fun y : Fin n → JetLeg × (ℤ × ℤ) =>
        sourceAnchoredAreaWeight κ s 0 (fun l => (y l).2) *
          ∑' i, ‖L i n (fun l => (y l).1) (fun l => (y l).2)‖) := by
    subst n
    exact sourceRGRawCenteredColumns_completeMass G.kappa_nonneg hρ G.scale_pos U v hv k
  have hsplit (n : ℕ) (hn : n = 2 * k + 2) (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      sourceRGRawMarginalRemainder U n b y = ∑' i, L i n b y := by
    subst n
    exact (sourceRGRawMarginalRemainder_eq_centeredColumns_of_weightedCoordinates
      G.kappa_nonneg hρ G.scale_pos U v hv k b y).2
  have hAll := sourceRGRawMarkedExpansion_jointMass_of_shellControl G hs₁ d root pivot K L (hL _ hk) hA hOrd (hW _ hk)
  let F (y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ))
      (i : SourceRGRawSourceIndex) :=
    jetKernelOneStepInputProduct a
      (sourceRGRawMaskedInput a d.mask (Function.update K root (L i))) y *
      renormalizedVertexCumulant a
        (jetKernelOneStepCovariance g.value (fun l => y (Fin.castAdd d.external l)))
  have hRow (π : Equiv.Perm (Fin d.external)) :=
    sourceRGRawMarkedExpansion_rowMass_of_jointMass G.kappa_nonneg G.scale_pos F hAll α π
  refine ⟨?_, fun x => ?_⟩
  · let V (i : SourceRGRawSourceIndex) := sourceRGRawMaskedInput a d.mask (Function.update K root (L i))
    have h := sourceRGAlternatingContraction_summable_rows_of_jointMass
      (q := d.pairs) (n := d.external) a g.value V α
      (fun π => (hRow π).congr (fun w => by
        simp only [F, jetKernelOneStepOccurrences, Fin.append_left]
        rfl))
    refine h.congr (fun w => congrArg norm ?_)
    change _ = sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value (V w.2))
      d.external α w.1
    rw [sourceRGRawSector, dite_eq_left rfl]
  · let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let Q := Fin d.external → ℤ × ℤ
    let e (z : Z × SourceRGRawSourceIndex) : (Q × Z) × SourceRGRawSourceIndex :=
      ((x, z.1), z.2)
    have he : Function.Injective e := fun z w h =>
      Prod.ext (congrArg (fun u : (Q × Z) × SourceRGRawSourceIndex => u.1.2) h)
        (congrArg (fun u : (Q × Z) × SourceRGRawSourceIndex => u.2) h)
    have hT (π : Equiv.Perm (Fin d.external)) := (hRow π).comp_injective he
    have h := sourceRGRawColorContraction_update_tsum_of_signedMass g d root K L α x
      (fun π => (hT π).congr (fun z => by
        change ‖F (jetKernelOneStepOccurrences z.1 (α ∘ π) (x ∘ π)) z.2‖ = _
        simp only [F, jetKernelOneStepOccurrences, Fin.append_left]
        rfl))
    let Y : SourceRGRawKernel := fun n b y => ∑' i, L i n b y
    have hinput : sourceRGRawMaskedInput a d.mask (Function.update K root (sourceRGRawMarginalRemainder U)) =
        sourceRGRawMaskedInput a d.mask (Function.update K root Y) := by
      funext i b y
      by_cases hi : i = root
      · subst i
        simp only [sourceRGRawMaskedInput, Function.update_self, hsplit _ hk, Y]
      · simp only [sourceRGRawMaskedInput, Function.update_of_ne hi]
    change sourceRGRawSector (jetKernelOneStepAlternatingContraction a g.value
      (sourceRGRawMaskedInput a d.mask (Function.update K root (sourceRGRawMarginalRemainder U))))
      d.external α x = _
    rw [hinput]
    exact h

/-- A bounded outgoing test can be taken either before or after
summing the signed marked expansion. Both orders sum the same
absolutely convergent position and column series (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRaw_tested_tsum_of_jointRows {X I : Type*}
    (L : X → I → ℂ) (hL : Summable (fun z : X × I => ‖L z.1 z.2‖))
    (ψ : X → ℂ) {M : ℝ} (hψ : ∀ x, ‖ψ x‖ ≤ M) :
    Summable (fun x => (∑' i, L x i) * ψ x) ∧
      (∑' x, (∑' i, L x i) * ψ x) = ∑' i, ∑' x, L x i * ψ x := by
  have h : Summable (fun z : X × I => ‖L z.1 z.2 * ψ z.1‖) :=
    (hL.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hψ z.1) (norm_nonneg _))
  have hF := h.of_norm
  have hswap : (∑' z : X × I, L z.1 z.2 * ψ z.1) =
      ∑' z : I × X, L z.2 z.1 * ψ z.2 :=
    ((Equiv.prodComm I X).tsum_eq (fun z : X × I => L z.1 z.2 * ψ z.1)).symm
  have hx (x : X) : (∑' i, L x i * ψ x) = (∑' i, L x i) * ψ x := by
    rw [tsum_mul_right]
  refine ⟨hF.prod.congr (fun x => hx x), ?_⟩
  simp_rw [← hx]
  exact hF.tsum_prod.symm.trans (hswap.trans hF.prod_symm.tsum_prod)

end TiltedIsing.Impl.RG
