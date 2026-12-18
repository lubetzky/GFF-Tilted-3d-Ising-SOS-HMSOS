-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickMass

import TiltedIsing.Impl.RG.RenormalizedTreeVertexScaling
import Mathlib.Tactic

/-! # Field factorials and signed summation of the complete Wick histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- At the contracting scale, the mass of a single compatible history
has exactly the outgoing engineering dimension. The ordered output norm
cancels the numerator of the field conversion, the incoming masses
cancel its denominator, and the sibling factorial remains. -/
theorem wickHistory_engineering_factor
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (s c₁ cΓ : ℝ) (hs : 0 < s) (N : Fin (r + 1) → ℝ) :
    ‖jetKernelOneStepDatumNormalization a‖ / ((n.factorial : ℝ) * ((r + 1).factorial : ℝ)) *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
        ∏ i, (((a.words i).length.factorial : ℝ) *
          renormalizedTreeEngineeringMass (a.words i).length s * N i)) =
      (cΓ ^ (q - r) * c₁ ^ r / ((r + 1).factorial : ℝ)) *
        renormalizedTreeEngineeringMass n s * ∏ i, N i := by
  let f i := (a.words i).length
  let F : ℝ := ∏ i, ((f i).factorial : ℝ)
  let P : ℝ := ∏ i, renormalizedTreeEngineeringMass (f i) s
  let u : ℝ := ∏ i, N i
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hr : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
  have hnorm : ‖jetKernelOneStepDatumNormalization a‖ = n.factorial / F := by
    rw [jetKernelOneStepDatumNormalization, norm_div, Complex.norm_natCast, norm_prod]
    simp only [Complex.norm_natCast, F, f]
  have hP := renormalizedVertex_engineering_balance a
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).2.1 s hs
  rw [Real.rpow_natCast, Real.rpow_neg hs.le, Real.rpow_natCast] at hP
  rw [hnorm, mul_pow, div_pow]
  simp only [Finset.prod_mul_distrib]
  change n.factorial / F / ((n.factorial : ℝ) * ((r + 1).factorial : ℝ)) *
    (cΓ ^ (q - r) * s ^ (q - r) * (c₁ ^ r / s ^ r) * (F * P * u)) = _
  rw [← hP, div_eq_mul_inv (a := c₁ ^ r)]
  change _ = cΓ ^ (q - r) * c₁ ^ r / ((r + 1).factorial : ℝ) *
    (s ^ (q - r) * (s ^ r)⁻¹ * P) * u
  field_simp

/-- The unnormalized signed contraction is the sum of the same BBF
histories that occur in the strong spatial mass estimate. The named
absolute convergence hypothesis is only for this sum interchange. -/
theorem contraction_eq_sum_wickHistory_of_summable {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    let F := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (z : Fin (q + q) → L × X) =>
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) h.1.val h.2.val
    (∀ h, Summable (fun z => ‖F h z‖)) →
      jetKernelOneStepContraction a g K α x = ∑ h, ∑' z, F h z := by
  classical
  intro F hF
  have hC (z : Fin (q + q) → L × X) :
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) h.1.val h.2.val := by
    let B (S : Finset (ForestPair (Fin (r + 1)))) (c : ContractionHistory q S.toList.length) :=
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) S c
    rw [renormalizedVertexCumulant_eq_bbf a heven, Fintype.sum_sigma]
    change (∑ S ∈ wickSpanningTrees, ∑ c ∈ compatibleContractionHistories S.toList
      a.blackVertex a.whiteVertex, B S c) = ∑ S : {S // S ∈ wickSpanningTrees},
        ∑ c : {c // c ∈ compatibleContractionHistories S.val.toList
          a.blackVertex a.whiteVertex}, B S.val c.val
    refine (Finset.sum_coe_sort _ _).symm.trans ?_
    apply Finset.sum_congr rfl
    intro S _
    exact (Finset.sum_coe_sort _ _).symm
  have he (z : Fin (q + q) → L × X) :
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) = ∑ h, F h z := by
    rw [hC, Finset.mul_sum]
  simp only [jetKernelOneStepContraction, he]
  exact Summable.tsum_finsetSum (fun h _ => (hF h).of_norm)

private theorem wickWeight_one_le {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (x : Fin (q + q + n) → Pt) (κ s : ℝ) (hκ : 0 ≤ κ) :
    1 ≤ Real.exp (κ * joinedWickTreeCost a h.2.val x s) := by
  exact Real.one_le_exp (mul_nonneg hκ (joinedWickTreeCost_nonneg a h.2.val x s))

private theorem restrict_pinned_wick {L X : Type*} [Zero X] {q n : ℕ}
    (α : Fin n → L) (x : Fin n → X) (pin : Fin n) (hx : x pin = 0)
    (P : (Fin (q + q + n) → L × X) → ℝ)
    (hs : Summable (fun z : {z // (z (Fin.natAdd (q + q) pin)).2 = 0} => P z.val)) :
    Summable (fun z => P (jetKernelOneStepOccurrences z α x)) := by
  let e (z : Fin (q + q) → L × X) :
      {u : Fin (q + q + n) → L × X // (u (Fin.natAdd (q + q) pin)).2 = 0} :=
    ⟨jetKernelOneStepOccurrences z α x, by simp [jetKernelOneStepOccurrences, hx]⟩
  have he : Function.Injective e := by
    intro z w hw
    funext i
    have hi := congrArg (fun u : {z : Fin (q + q + n) → L × X //
      (z (Fin.natAdd (q + q) pin)).2 = 0} => u.val (Fin.castAdd n i)) hw
    simpa only [e, jetKernelOneStepOccurrences, Fin.append_left] using hi
  exact hs.comp_injective he

private theorem wickInternalCovariance_eq {L X : Type*} {q n : ℕ}
    (g : L × X → L × X → ℂ) (z : Fin (q + q) → L × X)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepCovariance (q := q) g
      (fun i => jetKernelOneStepOccurrences z α x (Fin.castAdd n i)) =
        jetKernelOneStepCovariance g z :=
  congrArg (jetKernelOneStepCovariance (q := q) g)
    (funext fun i => Fin.append_left z (fun i => (α i, x i)) i)

private theorem wickPinnedRow_eq {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : L × X → L × X → ℂ)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (α : Fin n → L) (x : Fin n → X) (z : Fin (q + q) → L × X) :
    let u := jetKernelOneStepOccurrences z α x
    renormalizedVertexBBFChannel a
      (jetKernelOneStepCovariance g (fun i => u (Fin.castAdd n i))) h.1.val h.2.val =
    renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) h.1.val h.2.val := by
  dsimp only
  rw [wickInternalCovariance_eq]

/-- A fixed retained word and its position pin restrict the already
summable full spatial mass. This gives the absolute sums used to assemble
the actual one-shell signed coefficient. -/
theorem contraction_eq_sum_wickHistory_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → JetKernel p)
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (pin : Fin d.external) (hx : x pin = 0) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (hpin : (d.family.words root).get (pivot root) = Fin.natAdd (d.pairs + d.pairs) pin)
    (N : Fin (r + 1) → ℝ) :
    let M := jetKernelOneStepMaskedInput d.family d.mask (fun i => (K i).rescaleJets s)
    let gs := jetKernelOneStepJetPairing s g.value
    let A := fun i (y : {y : Fin (d.family.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) =>
      Real.exp (κ * conditionalRGPositionTreeLength s (fun j => (y.val j).2)) *
        ‖M i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    let F := fun (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (z : Fin (d.pairs + d.pairs) → JetLeg × Pt) =>
      jetKernelOneStepInputProduct d.family M (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance gs z) h.1.val h.2.val
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
      (∀ h, Summable (fun z => ‖F h z‖)) ∧
      jetKernelOneStepContraction d.family gs M α x = ∑ h, ∑' z, F h z := by
  classical
  intro M gs A F hAs hN
  have hF (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
      Summable (fun z => ‖F h z‖) := by
    let W (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
      Real.exp (κ * joinedWickTreeCost d.family h.2.val (fun i => (z i).2) s)
    let P (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
      W z * ‖jetKernelOneStepInputProduct d.family M z *
        renormalizedVertexBBFChannel d.family
          (jetKernelOneStepCovariance gs (fun i => z (Fin.castAdd d.external i)))
          h.1.val h.2.val‖
    have hh := wickHistory_pinnedMass_le_of_shellControl d h K hκ S pin root pivot
      hpin N hAs hN
    have hsum := restrict_pinned_wick α x pin hx P hh.1
    have hE (z : Fin (d.pairs + d.pairs) → JetLeg × Pt) :
        P (jetKernelOneStepOccurrences z α x) =
          W (jetKernelOneStepOccurrences z α x) * ‖F h z‖ := by
      exact congrArg (fun v => W (jetKernelOneStepOccurrences z α x) *
        ‖jetKernelOneStepInputProduct d.family M (jetKernelOneStepOccurrences z α x) * v‖)
        (wickPinnedRow_eq d.family gs h α x z)
    simp_rw [hE] at hsum
    exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => le_mul_of_one_le_left (norm_nonneg _)
        (wickWeight_one_le d.family h _ κ s hκ))
  refine ⟨hF, ?_⟩
  exact contraction_eq_sum_wickHistory_of_summable d.family
    (fun i => by rw [d.length]; exact d.even i) gs M α x hF

end TiltedIsing.Impl.RG.Packet3
