-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorGroupEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthComponentCount

/-! # The counted covariance birth bound on the original branching cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem sum_provider_first {P I : Type*} [Fintype P] [Fintype I]
    {J K : Type*} (f : P → I → J → K → ENNReal) :
    (∑' i, ∑' j, ∑' k, ∑ p, f p i j k) = ∑ p, ∑ i, ∑' j, ∑' k, f p i j k := by
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp only [tsum_fintype]

/-- Apply the numerical covariance count to the original color
envelopes. The input slices are chosen by allocation and tag provider
before the color. The factor for the required activity may be zero. -/
theorem sourceWickCovariance_env_of_countedColorSlices
    {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
      (e : SourceWord) (he : e.length = m + 1)
      (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
        Fin (d.family.words i).length)
      (F : Item5Cutoff) (κ τ c₁ δ : ℝ) (G Q d : ENNReal) (keep : List (Option ℕ) → Prop),
      0 ≤ c₁ → 0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → G < ⊤ → Q < ⊤ →
      ∀ (B : (r : ℕ) → (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) →
          (Fin (r + 2) → Item5InputComponent) →
          (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal),
      let wordOwner {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) := owner ∘ Fin.cast he
      (∀ r owner p c i,
        (Item5InputComponent.all.card : ENNReal) * (∑' n, ∑ l, B r owner p c i n l) ≤
          (if i = p then Q else if (subword e (wordOwner owner) i).length = 0 then ENNReal.ofReal δ else 1) *
            G ^ (subword e (wordOwner owner) i).length) →
      let a := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
      let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
      let lam := c₁ / cΓ
      let alloc {r : ℕ} (owner : Fin e.length → Fin (r + 2)) :=
        ENNReal.ofReal (((2 : ℝ) ^ e.length)⁻¹ *
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)))
      let term (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (p : Fin (r + 2))
          (c : Fin (r + 2) → Item5InputComponent) (W : JetKernelOneStepColorDatum (r + 2)) :=
        if r + 1 ≤ W.pairs then d * (alloc (wordOwner owner) * (ENNReal.ofReal
          (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W a θ lam) *
            ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then B r owner p c i (W.degree i) l else 0))
        else 0
      (∀ r owner c W, Env (CovarianceColorColumn.row (X := X) (Y := Y) (j := j)
        (d := W) (pivot := pivot r W) (owner := owner) (c := c) F κ τ b keep)
        (∑ p, term r owner p c W)) →
      let s := infraredScale D.shell j
      let A := X.sourceWickAddresses Y j false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        X.sourceWickMarkKind Y j false (v.1.atAnchor 0) v.2 ≠ .child
      Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (D.item5PositiveAddressTransport.wick X Y j false m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s (infraredScale D.shell (j + 1)) u v else 0)
        (Q * d * (G ^ e.length *
          (ENNReal.ofReal (C * (max 1 lam) ^ e.length) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r)))) := by
  obtain ⟨C, hC, hc⟩ := item5_covarianceBirth_countedSeries_of_componentSlices hb hΓ hdegree
  refine ⟨C, hC, ?_⟩
  intro D X Y j m e he pivot F κ τ c₁ δ G Q d keep h₁ hδ hδ₁ hsmall hG hQ B wordOwner hB
    a θ lam alloc term hrows s A covariance
  let E (r : ℕ) : (Fin (m + 1) → Fin (r + 2)) ≃ (Fin e.length → Fin (r + 2)) :=
    Equiv.arrowCongr (finCongr he.symm) (Equiv.refl _)
  have hE r owner : E r owner = wordOwner owner := rfl
  let B' r owner p c i n l := B r ((E r).symm owner) p c i n l
  have hB' r owner p c i :
      (Item5InputComponent.all.card : ENNReal) * (∑' n, ∑ l, B' r owner p c i n l) ≤
        (if i = p then Q else if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword e owner i).length := by
    have h := hB r ((E r).symm owner) p c i
    rw [← hE, (E r).apply_symm_apply] at h
    exact h
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcount := hc e s c₁ δ G Q d hs h₁ hδ hδ₁ hsmall hG hQ B' hB'
  have h := sourceWickCovariance_env_of_colorGroups X Y j m pivot F κ τ b keep
    (fun r owner c W => ∑ p, term r owner p c W) hrows
  refine h.of_le (fun _ _ => le_rfl) (le_trans (le_of_eq ?_) hcount)
  apply tsum_congr
  intro r
  rw [sum_provider_first (f := fun p owner c W => term r owner p c W)]
  apply Finset.sum_congr rfl
  intro p _
  refine Fintype.sum_equiv (E r) _ _ fun owner => ?_
  apply tsum_congr
  intro c
  apply tsum_congr
  intro W
  rw [show B' r (E r owner) p c = B r owner p c by
    dsimp only [B']
    rw [(E r).symm_apply_apply]]
  rw [hE]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
