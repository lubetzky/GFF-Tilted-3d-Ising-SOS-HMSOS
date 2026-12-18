-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksAllocatedContraction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksExteriorAverage
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedPatternSum
import Mathlib.Tactic

/-! # Rooted placement mass of a complete datum -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- The complete retained field support together with the ordered source word's endpoints. -/
@[expose] noncomputable def correctionOutputSupport {n m : ℕ} (z : Fin n → JetLeg × Pt)
    (e : Fin m → CoefficientRgEdge) : Finset FieldOccurrence :=
  firstBulkSourceMarkedSupport (Finset.univ.image fun i => (correctionSite (z i)).1) (counts e)

theorem correctionOutputSupport_perm {n m : ℕ} (z : Fin n → JetLeg × Pt)
    (e : Fin m → CoefficientRgEdge) (π : Equiv.Perm (Fin n)) :
    correctionOutputSupport (z ∘ π) e = correctionOutputSupport z e := by
  unfold correctionOutputSupport
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩

private theorem alternating_mul {L X : Type*} {n : ℕ} (c : ℂ)
    (row : (Fin n → L) → (Fin n → X) → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun a p => c * row a p) α x =
      c * jetKernelOneStepAlternating row α x := by
  simp only [jetKernelOneStepAlternating]
  simp_rw [← mul_left_comm c (Equiv.Perm.sign _ : ℂ)]
  rw [← Finset.mul_sum, mul_left_comm]

private theorem allocate_eq_sum_factor {r : ℕ} (l : SourceWord)
    (U : SourceWord → Raw) (row : (Fin r → Raw) → ℂ) :
    allocate l U row =
      ∑ owner : Fin l.length → Fin r,
        (sourceAllocationFactor owner : ℂ) * row (fun i => U (subword l owner i)) := by
  simp only [allocate, Finset.mul_sum, sourceAllocationFactor_eq_subword, mul_assoc]

private theorem tsum_allocation_placement {X Z E I : Type*}
    (B : (m : ℕ) → (Fin m → E) → X → Z → (Fin m → I) → ℝ≥0∞) :
    (∑' (m : ℕ) (e : Fin m → E) (x : X) (owner : Fin m → I) (z : Z), B m e x z owner) =
      ∑' (x : X) (z : Z) (m : ℕ) (e : Fin m → E) (owner : Fin m → I), B m e x z owner := by
  calc
    _ = ∑' m, ∑' x, ∑' e, ∑' owner, ∑' z, B m e x z owner :=
      tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' x, ∑' m, ∑' e, ∑' owner, ∑' z, B m e x z owner := ENNReal.tsum_comm
    _ = _ := by
      refine tsum_congr fun x => ?_
      calc
        _ = ∑' m, ∑' e, ∑' z, ∑' owner, B m e x z owner :=
          tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
        _ = ∑' m, ∑' z, ∑' e, ∑' owner, B m e x z owner :=
          tsum_congr fun _ => ENNReal.tsum_comm
        _ = _ := ENNReal.tsum_comm

/-- At fixed complete child degrees the signed allocation and exterior average
are bounded by one rooted pattern sum, including when the retained field word is empty. -/
theorem correctionDatum_mass_le_of_inner_summable
    [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a₀ c₀ a c D : Pos) {R ρ : ℝ≥0}
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk a₀ c₀ R < ⊤)
    {κ s c₁ g : ℝ} (G : JetKernelTreeShellControl (pairing T) κ s c₁ g)
    (hs₁ : s ≤ 1) (hD : 4 * max 1 c.val * max 1 (Real.sqrt g) ≤ D.val)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (heven : ∀ v, Even (f.words v).length)
    (mask : (v : Fin (r+1)) → (Fin (f.words v).length → JetLeg) → Prop)
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (hk : ∀ u v, k u v = k v u)
    (hC : ∀ b w : JetLeg × Pt,
      ENNReal.ofReal (‖(pairing T).value b w‖ *
        Real.exp (2*a.val*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
          k (correctionSite b).1 (correctionSite w).1)
    (root : FieldOccurrence)
    (hinner : ∀ (α : Fin n → JetLeg) (x : Fin n → Pt) (l : SourceWord)
        (owner : Fin l.length → Fin (r+1)),
      (firstBulkSourceMarkedSupport (Finset.univ.image
        fun i => (correctionSite (α i, x i)).1) (counts l.get)).Nonempty →
      Summable (fun z : Fin (q+q) → JetLeg × Pt =>
        ‖jetKernelOneStepInputProduct f
          (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
          (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant f (jetKernelOneStepCovariance (pairing T).value z)‖)) :
    let M (p : Fin (r+1) → CorrectionPattern) :=
      if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
        firstTreePatternTupleWeight correctionPatternSupport
          (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
          (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0
    (∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × Pt),
      if root ∈ correctionOutputSupport z e then
        ENNReal.ofReal (‖allocate (List.ofFn e) (input T) (fun K =>
          jetKernelOneStepAlternatingContraction f (pairing T).value
            (sourceRGRawMaskedInput f mask K) (Prod.fst ∘ z) (Prod.snd ∘ z))‖ *
          (c.val^n / n.factorial) * ρ.val^m *
          Real.exp (a.val * anchoredTreeLength (correctionOutputSupport z e)) *
          (∏ i, (4 : ℝ)^(f.words i).length)) else 0) ≤
    ∑' (y : (i : Fin (r+1)) → Fin (f.words i).length → JetLeg × Pt)
      (μ : Fin (r+1) → FirstBulkSourceMultiIndex),
      M (fun i => ⟨(f.words i).length, y i, μ i⟩) := by
  intro M
  let B (m : ℕ) (e : Fin m → CoefficientRgEdge) (x : Fin n → JetLeg × Pt)
      (z : Fin (q+q) → JetLeg × Pt) (owner : Fin m → Fin (r+1)) :=
    let μ := (↑(List.ofFn fun i => (owner i, e i)) :
      Multiset (Fin (r+1) × CoefficientRgEdge)).toFinsupp
    ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) *
      M (fun v => ⟨(f.words v).length, Fin.append z x ∘ (f.words v).get, μ.curry v⟩)
  calc
    _ ≤ ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (x : Fin n → JetLeg × Pt) (owner : Fin m → Fin (r+1)) (z : Fin (q+q) → JetLeg × Pt), B m e x z owner := by
      refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun e => ?_
      let l := List.ofFn e
      let ownerOf (owner : Fin m → Fin (r+1)) : Fin l.length → Fin (r+1) :=
        owner ∘ Fin.cast (List.length_ofFn (f := e))
      let row (owner : Fin l.length → Fin (r+1)) :=
        jetKernelOneStepNormalizedContraction f (pairing T).value
          (sourceRGRawMaskedInput f mask (fun v => input T (subword l owner v)))
      let weight (x : Fin n → JetLeg × Pt) :=
        if root ∈ correctionOutputSupport x e then
          (c.val^n / n.factorial) * ρ.val^m *
            Real.exp (a.val * anchoredTreeLength (correctionOutputSupport x e)) *
            (∏ i, (4 : ℝ)^(f.words i).length) else 0
      have hw (x) : 0 ≤ weight x := by
        dsimp only [weight]
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity [c.property])
            (pow_nonneg ρ.coe_nonneg _)) (Real.exp_pos _).le) (by positivity)
        · exact le_rfl
      have hperm (x) (π : Equiv.Perm (Fin n)) : weight (x ∘ π) = weight x := by
        simp only [weight, correctionOutputSupport_perm]
      calc
        _ ≤ ∑' x, ∑ owner : Fin l.length → Fin (r+1),
            ENNReal.ofReal (‖(sourceAllocationFactor owner : ℂ) *
              jetKernelOneStepAlternating (row owner) (Prod.fst ∘ x) (Prod.snd ∘ x)‖ *
              weight x) := by
          apply ENNReal.tsum_le_tsum
          intro x
          by_cases hr : root ∈ correctionOutputSupport x e
          · let term (owner : Fin l.length → Fin (r+1)) :=
              (sourceAllocationFactor owner : ℂ) *
                jetKernelOneStepAlternating (row owner) (Prod.fst ∘ x) (Prod.snd ∘ x)
            have halloc :
                allocate l (input T) (fun K => jetKernelOneStepAlternatingContraction f
                  (pairing T).value (sourceRGRawMaskedInput f mask K)
                  (Prod.fst ∘ x) (Prod.snd ∘ x)) = ∑ owner, term owner := allocate_eq_sum_factor l (input T) _
            calc
              _ = ENNReal.ofReal (‖∑ owner, term owner‖ * weight x) := by
                rw [show List.ofFn e = l from rfl, halloc]
                simp only [hr, ite_true, weight, mul_assoc]
              _ ≤ ENNReal.ofReal ((∑ owner, ‖term owner‖) * weight x) :=
                ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (norm_sum_le Finset.univ term) (hw x))
              _ = _ := by
                rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
                exact fun i _ => mul_nonneg (norm_nonneg _) (hw x)
          · simp [hr, weight]
        _ = ∑ owner : Fin l.length → Fin (r+1), ∑' x,
            ENNReal.ofReal (‖(sourceAllocationFactor owner : ℂ) *
              jetKernelOneStepAlternating (row owner) (Prod.fst ∘ x) (Prod.snd ∘ x)‖ *
              weight x) := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
        _ ≤ ∑ owner : Fin l.length → Fin (r+1), ∑' x,
            ENNReal.ofReal (‖(sourceAllocationFactor owner : ℂ) *
              row owner (Prod.fst ∘ x) (Prod.snd ∘ x)‖ * weight x) := by
          refine Finset.sum_le_sum fun owner _ => ?_
          have h := correctionExteriorAverage_tsum_le
            (fun α p => (sourceAllocationFactor owner : ℂ) * row owner α p) weight hw hperm
          simpa only [alternating_mul] using h
        _ = ∑' x, ∑ owner : Fin m → Fin (r+1),
            ENNReal.ofReal (‖(sourceAllocationFactor (ownerOf owner) : ℂ) *
              row (ownerOf owner) (Prod.fst ∘ x) (Prod.snd ∘ x)‖ * weight x) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact ((Equiv.arrowCongr (finCongr (List.length_ofFn (f := e))).symm
            (Equiv.refl (Fin (r+1)))).sum_comp _).symm
        _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [tsum_fintype]
          refine Finset.sum_le_sum fun owner _ => ?_
          have h := correctionAllocatedContraction_le T a₀ c₀ a c D (ρ := ρ) hR hW G hs₁ hD
            f heven (Prod.fst ∘ x) (Prod.snd ∘ x) l (ownerOf owner) mask k hk hC root
            (hinner _ _ _ _)
          have hl : ∀ i : Fin l.length, l.get i = e (Fin.cast (List.length_ofFn (f := e)) i) :=
            List.get_ofFn e
          have hx' : (fun i => ((Prod.fst ∘ x) i, (Prod.snd ∘ x) i)) = x := by funext i; exact Prod.eta _
          have hp : List.ofFn (fun i => (ownerOf owner i, l.get i)) =
              List.ofFn (fun i => (owner i, e i)) := by
            simpa only [hl, ownerOf, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using
              (List.ofFn_congr (List.length_ofFn (f := e))
                (fun i => (ownerOf owner i, l.get i)))
          have hcounts : counts l.get = counts e := by
            unfold counts
            rw [List.ofFn_get]
          have hS : firstBulkSourceMarkedSupport
              (Finset.univ.image fun i =>
                (correctionSite ((Prod.fst ∘ x) i, (Prod.snd ∘ x) i)).1) (counts l.get) =
                correctionOutputSupport x e := by
            simp only [correctionOutputSupport, hcounts, Function.comp_apply, Prod.eta]
          dsimp only at h
          simp only [counts_subword_eq_curry, hp, jetKernelOneStepOccurrences, hx', hS] at h
          simp only [show l.length = m from List.length_ofFn] at h
          by_cases hr : root ∈ correctionOutputSupport x e
          · simp only [weight, ite_eq_left hr, B, M, mul_ite, mul_zero]
            rw [ite_eq_left hr] at h
            apply le_trans ?_ h
            apply ENNReal.ofReal_le_ofReal
            dsimp only [row]
            simp only [mul_assoc]
            exact le_rfl
          · simp [weight, hr]
    _ = _ := (tsum_allocation_placement B).trans (correctionPlacedPattern_tsum f M)

end TiltedIsing.Impl.RG.P188
