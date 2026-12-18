-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedPatternSum
import Mathlib.Tactic

/-! # Finiteness for the internal labels of a fixed retained word -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- Fixing the retained positions, source word and allocation in the
complete positive sum preserves finiteness of the internal-label slice. -/
theorem correctionPlacedPattern_fixed_le
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (M : (Fin r → CorrectionPattern) → ℝ≥0∞) (x : Fin n → JetLeg × Pt)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (owner : Fin m → Fin r) :
    let μ := (↑(List.ofFn fun k => (owner k, e k)) :
      Multiset (Fin r × CoefficientRgEdge)).toFinsupp
    let S := ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ))
    (∑' z : Fin (q+q) → JetLeg × Pt, S *
      M (fun v => ⟨(f.words v).length, Fin.append z x ∘ (f.words v).get, μ.curry v⟩)) ≤
    ∑' p, M p := by
  intro μ S
  let A (x : Fin n → JetLeg × Pt) (z : Fin (q+q) → JetLeg × Pt)
      (m : ℕ) (e : Fin m → CoefficientRgEdge) (owner : Fin m → Fin r) :=
    let μ := (↑(List.ofFn fun k => (owner k, e k)) :
      Multiset (Fin r × CoefficientRgEdge)).toFinsupp
    ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
      M (fun v => ⟨(f.words v).length, Fin.append z x ∘ (f.words v).get, μ.curry v⟩)
  calc
    _ = ∑' z, A x z m e owner := rfl
    _ ≤ ∑' (x' : Fin n → JetLeg × Pt) (z' : Fin (q+q) → JetLeg × Pt)
        (m' : ℕ) (e' : Fin m' → CoefficientRgEdge) (owner' : Fin m' → Fin r),
        A x' z' m' e' owner' := by
      refine le_trans ?_ (ENNReal.le_tsum (f := fun x' =>
        ∑' (z' : Fin (q+q) → JetLeg × Pt) (m' : ℕ)
          (e' : Fin m' → CoefficientRgEdge) (owner' : Fin m' → Fin r),
          A x' z' m' e' owner') x)
      refine ENNReal.tsum_le_tsum fun z => ?_
      exact (ENNReal.le_tsum (f := A x z m e) owner).trans
        ((ENNReal.le_tsum (f := fun e' => ∑' owner', A x z m e' owner') e).trans
          (ENNReal.le_tsum (f := fun m' =>
            ∑' (e' : Fin m' → CoefficientRgEdge) (owner' : Fin m' → Fin r),
              A x z m' e' owner') m))
    _ = ∑' (y : (v : Fin r) → Fin (f.words v).length → JetLeg × Pt)
          (u : Fin r → FirstBulkSourceMultiIndex),
          M (fun v => ⟨(f.words v).length, y v, u v⟩) :=
      correctionPlacedPattern_tsum f M
    _ ≤ ∑' p, M p := by
      let place (a : ((v : Fin r) → Fin (f.words v).length → JetLeg × Pt) ×
          (Fin r → FirstBulkSourceMultiIndex)) (v : Fin r) : CorrectionPattern :=
        ⟨(f.words v).length, a.1 v, a.2 v⟩
      have hi : Function.Injective place := by
        intro a b h
        apply Prod.ext
        · funext v
          exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (congrFun h v)).2)
        · funext v
          exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (congrFun h v)).2)
      exact (ENNReal.tsum_prod' (f := M ∘ place)).symm.le.trans
        (ENNReal.tsum_comp_le_tsum_of_injective hi M)

/-- The unmasked placed estimate gives actual inner-label summability
on the positive radius. Each supplied colour mask can only drop terms. -/
theorem correctionInner_summable_of_patternMass
    [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a₀ c₀ a c D : Pos) {R ρ : ℝ≥0}
    (hR : 0 < R) (hρ : 0 < ρ)
    (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    {κ s c₁ g : ℝ} (G : JetKernelTreeShellControl (pairing T) κ s c₁ g)
    (hs₁ : s ≤ 1) (hD : 4 * max 1 c.val * max 1 (Real.sqrt g) ≤ D.val)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (heven : ∀ v, Even (f.words v).length)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (l : SourceWord) (owner : Fin l.length → Fin (r+1))
    (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop)
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ u v, k u v = k v u)
    (hC : ∀ b w : JetLeg × Pt,
      ENNReal.ofReal (‖(pairing T).value b w‖ *
        Real.exp (2*a.val*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
          k (correctionSite b).1 (correctionSite w).1)
    (root : FieldOccurrence) (hr : root ∈ firstBulkSourceMarkedSupport
      (Finset.univ.image fun i => (correctionSite (α i, x i)).1) (counts l.get))
    (hfin : (∑' p : Fin (r+1) → CorrectionPattern,
      if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
        firstTreePatternTupleWeight correctionPatternSupport
          (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
          (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0) < ⊤) :
    Summable (fun z : Fin (q+q) → JetLeg × Pt =>
      ‖jetKernelOneStepInputProduct f
          (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
          (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)‖) := by
  let U := firstBulkSourceMarkedSupport
    (Finset.univ.image fun i => (correctionSite (α i, x i)).1) (counts l.get)
  let E (z : Fin (q+q) → JetLeg × Pt) :=
    jetKernelOneStepInputProduct f (fun v b u => input T (subword l owner v) (f.words v).length b u)
      (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)
  let N := jetKernelOneStepDatumNormalization f
  let A := (sourceAllocationFactor owner : ℂ)
  let weight := (c.val^n / (n.factorial : ℝ)) * (ρ : ℝ)^l.length *
    Real.exp (a.val * anchoredTreeLength U) * (∏ i, (4 : ℝ)^(f.words i).length)
  have hweight : 0 < weight := by
    dsimp only [weight]
    positivity [c.property, hρ]
  let M (p : Fin (r+1) → CorrectionPattern) :=
    if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
      firstTreePatternTupleWeight correctionPatternSupport
        (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
        (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0
  let μ := (↑(List.ofFn fun j => (owner j, l.get j)) :
    Multiset (Fin (r+1) × CoefficientRgEdge)).toFinsupp
  let B (z : Fin (q+q) → JetLeg × Pt) :=
    ENNReal.ofReal ((∏ j ∈ μ.support, ((μ j).factorial : ℝ)) / (l.length.factorial : ℝ)) *
      M (fun v => ⟨(f.words v).length,
        jetKernelOneStepOccurrences z α x ∘ (f.words v).get, μ.curry v⟩)
  have hB : (∑' z, B z) < ⊤ :=
    (correctionPlacedPattern_fixed_le f M (fun i => (α i,x i)) l.get owner).trans_lt hfin
  have hBrow (z : Fin (q+q) → JetLeg × Pt) :
      ENNReal.ofReal (‖N * (A * E z)‖ * weight) ≤ B z := by
    have h := correctionPlacedRow_le_pattern T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD
      f heven z α x l owner k hk (fun _ _ => hC _ _) root
    dsimp only at h
    rw [ite_eq_left hr] at h
    simp_rw [counts_subword_eq_curry] at h
    convert h using 1
    · dsimp only [N, A, E, weight, U]
      congr 1
      ring
    · dsimp only [B, M, μ, Function.comp_def]
      split_ifs <;> simp
  have hu := (contraction_summable_and_weighted_le_of_placedMajorant
    (fun z => N * (A * E z)) B hweight hB hBrow).1
  have hN : N ≠ 0 := by
    unfold N jetKernelOneStepDatumNormalization
    exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
      (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (f.words i).length)
  have hA : A ≠ 0 := by
    have h : 0 < sourceAllocationFactor owner := by
      unfold sourceAllocationFactor
      positivity
    exact Complex.ofReal_ne_zero.mpr h.ne'
  simp only [norm_mul] at hu
  have hE := (summable_mul_left_iff (norm_pos_iff.mpr hA).ne').mp
    ((summable_mul_left_iff (norm_pos_iff.mpr hN).ne').mp hu)
  refine hE.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [E, jetKernelOneStepInputProduct, norm_prod, sourceRGRawMaskedInput] using
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
      unfold sourceRGRawMaskedInput
      split_ifs <;> simp :
      (∏ v, ‖sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)) v
        (fun j => ((jetKernelOneStepOccurrences z α x) ((f.words v).get j)).1)
        (fun j => ((jetKernelOneStepOccurrences z α x) ((f.words v).get j)).2)‖) ≤
      ∏ v, ‖input T (subword l owner v) (f.words v).length
        (fun j => ((jetKernelOneStepOccurrences z α x) ((f.words v).get j)).1)
        (fun j => ((jetKernelOneStepOccurrences z α x) ((f.words v).get j)).2)‖)

end TiltedIsing.Impl.RG.P188
