-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RemainderMarkedHasSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SingletonProductionLimit

/-! # Signed singleton exhaustion through the source sampler -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- On a singleton word, the one-sided envelopes supply the moments of
the moving sampler. The absolute chronological mass then identifies
the signed series with the production remainder difference. -/
theorem hasSum_singletonRemainder_of_fieldLimits_and_occurrenceEnvelopes
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (e : CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (κ b s : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hts : infraredScale D.shell (j + 1) ≤ s) {τ : ℝ} (hτ : 0 ≤ τ)
    {cap : ENNReal} (hcap : cap < ⊤) :
    let t := infraredScale D.shell (j + 1)
    let o := Item5Observation.remainder (e, []) n l x
    (∀ F : Item5Cutoff, (∑' k, jointSectorMass
      (finiteMassKernel X Y F.1 F.2 hValid j 1) κ b t k 0) ≤ cap) →
    (∀ B ∈ ({X, Y} : Set (Item5PrimitivePrefix D)),
      let A (p : Item5RemainderSlot) := B.addressField j p (B.addressRemainder j)
      let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
        (B.translateField j u (B.translateRemainder u j) (r.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
      (∃ C : ENNReal, C < ⊤ ∧ ∀ F, Env (item5RelativeOccurrenceRow A (T 0) F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) C) ∧
      (∀ k a y, Tendsto
        (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).field (j := j)
          (fun i => B.history i.val) (B.source j) (F.1.lattice j) (B.paired j) [e] k a y)
        Item5Cutoff.exhaustion
        (𝓝 (orderedField (B.paired j) (B.sourcePrepared j) [e] k a y)))) →
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro t o hmarked hside A
  have hlim (B : Item5PrimitivePrefix D) (hB : B ∈ ({X, Y} : Set (Item5PrimitivePrefix D))) :
      Tendsto (fun F : Item5Cutoff => finite B F.1 F.2 j o)
        Item5Cutoff.exhaustion (𝓝 (production B j o)) := by
    obtain ⟨⟨C, hC, henv⟩, hfield⟩ := hside B hB
    exact B.tendsto_singletonRemainder_of_fieldLimit_and_occurrenceEnvelopes j hValid e κ b s
      hκ hb hts hτ hC henv hfield n l x
  exact hasSum_remainder_of_finiteMass_and_limits X Y hValid j 0 n (fun _ => e) l x κ b hb
    hcap hmarked ((hlim Y (Set.mem_insert_of_mem _ rfl)).sub (hlim X (Set.mem_insert _ _)))

end TiltedIsing.Impl.RG.Packet3.Item5Observation
