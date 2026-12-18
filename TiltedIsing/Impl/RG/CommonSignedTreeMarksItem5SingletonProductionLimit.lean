-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearMoments

/-! # Singleton remainder exhaustion through the actual sampler -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- A common finite-cap envelope for the actual carry and Wick addresses
pays both sampler moments. Consequently the pointwise untrimmed field
limit passes through the fixed sampler for every singleton coefficient. -/
theorem tendsto_singletonRemainder_of_fieldLimit_and_occurrenceEnvelopes
    (B : Item5PrimitivePrefix D) (j : ℕ)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (e : CoefficientRgEdge) (κ b s : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hts : infraredScale D.shell (j + 1) ≤ s) {τ : ℝ} (hτ : 0 ≤ τ)
    {cap : ENNReal} (hcap : cap < ⊤) :
    let t := infraredScale D.shell (j + 1)
    let A (p : Item5RemainderSlot) := B.addressField j p (B.addressRemainder j)
    let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
      (B.translateField j u (B.translateRemainder u j) (r.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
    (∀ F, Env (item5RelativeOccurrenceRow A (T 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) →
    (∀ n l x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).field (j := j)
        (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j) [e] n l x)
      Item5Cutoff.exhaustion
      (𝓝 (orderedField (B.paired j) (B.sourcePrepared j) [e] n l x))) →
    ∀ n l x, Tendsto
      (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 j (.remainder (e, []) n l x))
      Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j (.remainder (e, []) n l x))) := by
  intro t A T henv hfield
  let KF (F : Item5Cutoff) :=
    (B.centeredPrefix F.1 j).untrimmed (j := j)
      (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j)
  let K := orderedField (B.paired j) (B.sourcePrepared j)
  let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  have hw (tags lines edges) : 1 ≤ w tags lines edges := by
    simp only [w, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  have hA (p : Item5RemainderSlot) : (A p).Nested :=
    B.nested_addressField j p (B.nested_addressRemainder j)
  have hval (F : Item5Cutoff) (p : Item5RemainderSlot) :
      ((A p).restrict F).value = KF F p.word p.degree p.legs p.positions := by
    rw [B.restrict_addressField]
    exact B.value_expandField F.1 j p _ (fun q =>
      (congrArg Item5FiniteExpansion.value (B.restrict_addressRemainder hValid j q F)).trans
        (B.value_expandRemainder F.1 hValid j q))
  have hK : Env (fun u (r : Item5RelativeSourceSlot 0) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖KF F (r.atAnchor u).word (r.atAnchor u).degree
        (r.atAnchor u).legs (r.atAnchor u).positions‖ₑ) cap :=
    (item5_relativeSigned_env_exhaustion_of_occurrences A T w κ b s t
      hA hw henv).of_le (fun u r => iSup_mono fun F => by rw [hval]) le_rfl
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hmom (a : Fin 2 → Fin 4) :=
    item5_bilinear_sampler_moments_of_env KF K e a κ b s t hκ hb ht hts hcap hK (hfield 2)
  choose M hmass hdom using fun a => (hmom a).2
  refine Item5Observation.tendsto_finiteSingletonRemainder_of_dominated B j (hValid j)
    e M t ht le_rfl ?_ ?_ hfield ?_
  · intro a
    simpa only [mul_assoc] using (hmom a).1
  · intro a
    simpa only [mul_assoc] using hmass a
  · exact fun a => Eventually.of_forall (hdom a)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
