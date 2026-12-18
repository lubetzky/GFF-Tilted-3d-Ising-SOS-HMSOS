-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChildRestore

/-! # Compare the original untouched branch row with its rooted product -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (parent rooted_parent_weight_eq)
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

private theorem trimOccurrenceMass_mul_weight (A : Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (E W : ENNReal) (i : A.Ix) :
    trimOccurrenceMass A F w (E * W) i = E * trimOccurrenceMass A F w W i := by
  unfold trimOccurrenceMass
  split <;> simp only [mul_assoc, mul_zero]

/-- Each original untouched column is controlled by the product of the
actual restored request rows. The tagged comparison assigns the tag to
one child and has the same signed primitive channel and factorial as
the untagged comparison. -/
theorem originalColumn_row_le_joined_products (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let slot := p.geometry.probeSlot
    let addr := (p.fieldAddress d).2
    let H : Hist j := fun i => X.history i.val
    let l := slot.legs
    let x := slot.positions
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let s := infraredScale D.shell j
    let E := ENNReal.ofReal (b ^ slot.degree / slot.degree.factorial *
      t ^ (-engineeringDimension slot.degree slot.word.length) * t ^ jetWordOrder l)
    let K := ‖addr.wickFactor (D := D) H (X.source j) d.mask (X.paired j).value l x‖ₑ
    let L := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).1
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).2))
    let factor := (d.external.factorial : ENNReal)⁻¹ * E * (K * L)
    let V k := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites d.family s (Prod.snd ∘ z) (anchor ∘ slot.word.get) addr.1 k)))
    let A := addr.requestFamily (D := D) H (X.source j) d.mask l x (X.addressRemainder j)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    ∀ i : (p₀.children X j d).Ix,
      let moved : (k : Fin (r + 2)) → (A k).Ix := restoreChildren X j d pivot v u i
      let row keep := item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
        (X.unchangedWickTransport j m) F (w keep) κ b s t u (p₀.originalColumn X j d i)
      let mass k keep := V k * trimOccurrenceMass (A k) F (w keep) 1 (moved k)
      row (fun _ => True) ≤ factor * ∏ k, mass k (fun _ => True) ∧
      row (fun ts => ∃ k ∈ ts, k ∈ tags) ≤
        factor * ∑ p, ∏ k, mass k (fun ts => k = p → ∃ k ∈ ts, k ∈ tags) := by
  intro p p₀ slot addr H l x z s E K L factor V A w i moved row mass
  let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s slot.endpointPositions)))
  let v' := restoreChildren X j d pivot v u i
  have hw : (parent d p₀.geometry).weight κ b s t u = E * W :=
    rooted_parent_weight_eq (D := D) d pivot v.geometry u κ b s t hb ht
  have hrow (keep : List (Option ℕ) → Prop) :
      row keep ≤ (d.external.factorial : ENNReal)⁻¹ * E *
        trimOccurrenceMass (p.children X j d) F (w keep) W v' := by
    have hr := originalColumn_row_le_restoredChildren X j d pivot v u F (w keep) κ b s t i
    rw [hw, trimOccurrenceMass_mul_weight, ← mul_assoc] at hr
    exact hr
  have hprod := addr.trimOccurrenceMass_branch_joined_products H (X.source j) d.mask
    (X.paired j).value l x (X.addressRemainder j) F hκ τ tags moved
  have join {a c f k p : ENNReal} (h₁ : a ≤ c * f) (h₂ : f ≤ k * p) : a ≤ (c * k) * p :=
    h₁.trans ((mul_le_mul_right h₂ c).trans_eq (mul_assoc _ _ _).symm)
  exact ⟨join (hrow (fun _ => True)) hprod.1,
    join (hrow (fun ts => ∃ k ∈ ts, k ∈ tags)) hprod.2⟩

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
