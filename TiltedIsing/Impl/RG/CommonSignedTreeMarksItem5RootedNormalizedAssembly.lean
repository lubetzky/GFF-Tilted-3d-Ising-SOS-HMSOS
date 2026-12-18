-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly

/-! # Assembling the normalized child envelopes on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem env_of_scaled {P I : Type} {row : P → I → ENNReal} {a cap : ENNReal}
    (ha : a ≠ 0) (ha' : a ≠ ⊤) (h : Env (fun u i => a * row u i) cap) :
    Env row (a⁻¹ * cap) := by
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun i => a⁻¹ * B i, fun u i => ?_, ?_⟩
  · have h := mul_le_mul_right (hB u i) a⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel ha ha', one_mul] at h
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum _

/-- Assemble the child occurrence envelopes with their incoming
engineering weights. Those positive weights are moved from the
children to the parent factor. The activity `q` stays outside the
tagged sum, including when it is zero. -/
theorem originalColumn_normalized_env_of_rootedRequestMass
    {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (F : Item5Cutoff)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) (tags : Set (Option ℕ))
    (e : Fin (r + 2) → ENNReal) (he : ∀ i, e i ≠ 0) (he' : ∀ i, e i ≠ ⊤)
    (q : ENNReal) (U T : Fin (r + 2) → ENNReal) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let row keep (u : Pt) (w : (childFamily X Y j d a₀).Ix) :=
      item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
        (D.item5PositiveAddressTransport.wick X Y j false m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u
        (originalColumn X Y j d a₀ w)
    let C := rootedBranchFactor X Y j d pivot v κ b t τ 0 * ∏ i, (e i)⁻¹
    (∀ i, Env (fun u a => e i * rootedRequestMass X Y j d pivot v F κ τ i all u a) (U i)) →
    (∀ i, Env (fun u a => e i * rootedRequestMass X Y j d pivot v F κ τ i tagged u a) (q * T i)) →
      Env (row all) (C * ∏ i, U i) ∧
      Env (row tagged) (q * (C * ∑ k, ∏ i, if i = k then T i else U i)) := by
  intro a₀ all tagged row C hU hT
  let U' i := (e i)⁻¹ * U i
  let T' i := (e i)⁻¹ * T i
  have hU' i : Env (rootedRequestMass X Y j d pivot v F κ τ i all) (U' i) :=
    env_of_scaled (he i) (he' i) (hU i)
  have hT' i : Env (rootedRequestMass X Y j d pivot v F κ τ i tagged) (q * T' i) := by
    have h := env_of_scaled (he i) (he' i) (hT i)
    convert h using 1
    dsimp only [T']
    ac_rfl
  obtain ⟨ha, ht'⟩ := originalColumn_env_of_rootedRequestMass X Y j d pivot v F hκ hb ht τ tags
    q U' T' hU' hT'
  have hprod : (∏ i, U' i) = (∏ i, (e i)⁻¹) * ∏ i, U i := Finset.prod_mul_distrib
  have htag (k : Fin (r + 2)) :
      (∏ i, if i = k then T' i else U' i) =
        (∏ i, (e i)⁻¹) * ∏ i, if i = k then T i else U i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      by_cases h : i = k <;> simp only [h, ite_true, ite_false, U', T']
  rw [hprod, ← mul_assoc] at ha
  simp_rw [htag, ← Finset.mul_sum, ← mul_assoc] at ht'
  exact ⟨ha, by simpa only [C, ← mul_assoc] using ht'⟩

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
