-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate

/-! # Sum untouched branches over the independent relative anchors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (rootedBranchFactor rootedBranchFactor_tsum_le_of_inherited
  env_sigma inheritedComponent_axes_of_selected normalized_parent_jetWeight_le)

/-- Sum the original untouched columns over the freely varying child
anchors. The child caps are measured in the incoming engineering and
jet weights and are uniform over these anchors. After the position
sum the outgoing jet power is paid by the incoming jet powers. Every
moved sine child keeps one radius factor, and a distinct tagged sibling
can supply the entire tag activity. -/
theorem originalColumn_untouchedAnchors_env_of_rootedRequestMass
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (q : ENNReal) (U T : Fin (r + 2) → ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let v (x : P) : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let H : Hist j := fun i => X.history i.val
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let n (i : Fin (r + 2)) := (a.words i).length
    let g i := b ^ n i / (n i).factorial *
      s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length)
    let e i := ENNReal.ofReal (g i * s ^ jetWordOrder (α ∘ (a.words i).get))
    let C := (d.external.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (b ^ d.external / d.external.factorial *
        t ^ (-engineeringDimension d.external (m + 1))) * ‖A‖ₑ *
      ENNReal.ofReal ((cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1) *
        ∏ i, (L i).elim 1 (fun _ => M * s)) *
      ∏ i, (ENNReal.ofReal (g i))⁻¹
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let v₀ (x : P) := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm (v x)
    let I (x : P) := ((v₀ x).children X j d).Ix
    let row keep (u : Pt) (p : Sigma I) :=
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
        (X.unchangedWickTransport j m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s t u
        ((v₀ p.1).originalColumn X j d p.2)
    (∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ x i, Env (fun u a => e i * rootedRequestMass X j d pivot (v x) F κ τ i all u a) (U i)) →
    (∀ x i, Env (fun u a => e i * rootedRequestMass X j d pivot (v x) F κ τ i tagged u a)
      (q * T i)) →
    Env (row all) (C * ∏ i, U i) ∧
      Env (row tagged) (q * (C * ∑ k, ∏ i, if i = k then T i else U i)) := by
  intro s t P v a α H L A n g e C all tagged v₀ I row hselected hU hT
  have haxes : D.loc = .sine ∧ 0 < j ∨ ∀ i, L i = none :=
    inheritedComponent_axes_of_selected d pivot owner c z H (X.source j) α hselected
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hts : t ≤ s := by
    change infraredScale D.shell (j + 1) ≤ s
    rw [infraredScale_succ D.shell j]
    exact half_le_self hs.le
  have hgpos i : 0 < g i := by unfold g; positivity
  have he i : e i ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (hgpos i) (pow_pos hs _)))
  have he' i : e i ≠ ⊤ := ENNReal.ofReal_ne_top
  let factor (x : P) := rootedBranchFactor X X j d pivot (v x).geometry κ b t τ 0 * ∏ i, (e i)⁻¹
  let B := (d.external.factorial : ENNReal)⁻¹ *
    ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1))) * ‖A‖ₑ
  let G := (cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)
  let R := ∏ i, (L i).elim 1 (fun _ => M * s)
  have hG : 0 ≤ G := by unfold G; positivity
  have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => by
    cases L i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
  let jExt := jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs))
  let jInt := jetWordOrder (α ∘ Fin.castAdd d.external ∘ Fin.castAdd d.pairs) +
    jetWordOrder (α ∘ Fin.castAdd d.external ∘ Fin.natAdd d.pairs)
  have hsum :
      (∑' x, rootedBranchFactor X X j d pivot (v x).geometry κ b t τ 0) ≤
        B * ENNReal.ofReal G * ENNReal.ofReal R *
          (ENNReal.ofReal (t ^ jExt) * ENNReal.ofReal (s ^ jInt)) := by
    refine (rootedBranchFactor_tsum_le_of_inherited X X j d pivot π owner h c 0 z
      (add_nonneg hκ hτ) hcΓ hM hg haxes).trans_eq ?_
    let E := b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1))
    have hE : 0 ≤ E := by unfold E; positivity
    let B₀ (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
    let W₀ (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
    let J := (∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B₀ i)) (α (B₀ i))) *
      ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W₀ i)) (α (W₀ i))
    have hcost : J = R * s ^ jInt := wickSineAxis_jetFactor_product L (M * s) s
      (α ∘ B₀) (α ∘ W₀)
    change (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * t ^ jExt) * ‖A‖ₑ *
      ENNReal.ofReal (G * J) = _
    rw [hcost, ENNReal.ofReal_mul hE, ENNReal.ofReal_mul hG, ENNReal.ofReal_mul hR]
    unfold B
    ac_rfl
  have hfactor : (∑' x, factor x) ≤ C := by
    simp only [factor, ENNReal.tsum_mul_right]
    refine (mul_le_mul_left hsum _).trans ?_
    change _ ≤ B * ENNReal.ofReal (G * R) * ∏ i, (ENNReal.ofReal (g i))⁻¹
    rw [ENNReal.ofReal_mul hG, ← mul_assoc B, mul_assoc (B * ENNReal.ofReal G * ENNReal.ofReal R)]
    apply mul_le_mul_right
    exact normalized_parent_jetWeight_le a α g hs ht.le hts hgpos
  have hrows (x : P) :
      Env (fun u i => row all u ⟨x, i⟩) (factor x * ∏ i, U i) ∧
      Env (fun u i => row tagged u ⟨x, i⟩)
        (q * (factor x * ∑ k, ∏ i, if i = k then T i else U i)) :=
    originalColumn_normalized_env_of_rootedRequestMass X j d pivot (v x) F
      hκ hb.le ht τ tags e he he' q U T (hU x) (hT x)
  constructor
  · refine (env_sigma _ _ (fun x => (hrows x).1)).of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left hfactor _
  · refine (env_sigma _ _ (fun x => (hrows x).2)).of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact mul_le_mul_right (mul_le_mul_left hfactor _) q

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
