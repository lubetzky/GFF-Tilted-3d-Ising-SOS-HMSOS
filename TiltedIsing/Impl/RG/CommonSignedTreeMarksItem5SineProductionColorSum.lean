-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryColorLimit

/-! # The moving production color series at a positive source word -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Positive unary colors and branching colors use the same finite
cutoff mass. At a branching color, the summability of its displaced
components identifies the limit of its signed centered rows with the
production coefficient. This gives the signed production color series
and the limit of the entire moving untrimmed field on either chart. -/
theorem tendsto_field_and_hasSum_of_cutoffMass_and_componentSummability
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (l : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff,
      (B.addressFieldRows j ⟨e.1 :: e.2, n + 1, l, x⟩ (B.addressRemainder j)).cutoffMass F
        (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    (hcomponent : ∀ d : Item5FieldColor (n + 1), 0 < d.siblings →
      B.ColorComponentsSummable j e d l x) :
    let H : Hist j := fun i => B.history i.val
    let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
    let U := B.sourcePrepared j
    let g := B.paired j
    let f := e.1 :: e.2
    let J := orderedField g U f (n + 1) l x
    Tendsto (fun F => (V F).field H (B.source j) (F.1.lattice j) g f (n + 1) l x)
      Item5Cutoff.exhaustion (𝓝 J) ∧
      HasSum (fun d : Item5FieldColor (n + 1) => d.productionCoefficient g U f l x)
        (J - U f (n + 1) l x) := by
  intro H V U g f J
  apply B.tendsto_field_and_hasSum_of_cutoffMass_and_colorLimits hValid j e l x hK hmass
    hordinary hsource
  intro d
  cases d with
  | inl c =>
    exact B.tendsto_unaryColor_of_cutoffMass hValid j e c l x hK hmass hordinary hsource
  | inr c =>
    let d : Item5FieldColor (n + 1) := .inr c
    letI branchNontrivial : Nontrivial (Fin (d.siblings + 1)) := by
      change Nontrivial (Fin (c.1 + 2))
      infer_instance
    have hd : 0 < d.siblings := Nat.succ_pos _
    exact B.tendsto_branchColor_of_cutoffMass_and_componentSummability hValid j e d l x
      hK hmass hordinary hsource (hcomponent d hd)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
