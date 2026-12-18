-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput
import TiltedIsing.Impl.RG.JetKernelTreeRetainedSigns
import Mathlib.Tactic

/-! # Sum short changes and long histories on the regular UV fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- After exterior alternation, a signed change in the order of the
emitted slots gives the same homogeneous chart row. -/
theorem sourcedJetChartAlternating_ofDegree_retained_reindex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {m n : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (π : Equiv.Perm (Fin (n + 2))) :
    let A := sourcedJetChartAlternating Γ e σ κ ρ s hρ hs
    let pack := sourcedJetChartOfDegree Γ e σ κ ρ s hρ hs n
    A (pack (fun a x => (π.sign : ℂ) * R (a ∘ π) (x ∘ π))) = A (pack R) := by
  intro A pack
  apply sourcedJetChartDecode_injective Γ e σ κ ρ s hρ hs
  dsimp only [A, pack]
  simp only [sourcedJetChartAlternating_decode, sourcedJetChartOfDegree_decode]
  funext k a x
  by_cases h : n = k
  · subst k
    simpa only [sourcedJetRowsOfDegree, dite_true] using
      jetKernelTree_alternating_retained_reindex R a x π
  · simp only [sourcedJetRowsOfDegree, dite_eq_right h]

/-- The alternating projection of the prepared seed can be taken at
the outer scale before re-encoding the same coefficients at restart. -/
theorem sourcedJetHalfCarry_alternating
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ) (σ κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (u : SourcedJetChart Γ) :
    let carry := sourcedJetHalfCarry Γ e σ κ ρ s hκ hρ hs
    carry (sourcedJetChartAlternating Γ e σ κ ρ s hρ hs u) =
      sourcedJetChartAlternating Γ e σ κ ρ (s / 2) hρ (half_pos hs) (carry u) := by
  intro carry
  apply sourcedJetChartDecode_injective Γ e σ κ ρ (s / 2) hρ (half_pos hs)
  dsimp only [carry]
  simp only [sourcedJetHalfCarry_decode, sourcedJetChartAlternating_decode]

private theorem norm_sub_tsum_lifts_le {I : Type*} {L : I → Type*}
    {C : Type*} [NormedAddCommGroup C] [CompleteSpace C]
    (short : I → Prop) (isShort : ∀ i, L i → Prop) (pick : ∀ i, L i)
    (hLift : ∀ i (u : L i), isShort i u ↔ u = pick i ∧ short i)
    (t : I → C) (p : (Σ i, L i) → C)
    (ht : Summable (fun i => ‖t i‖)) (hp : Summable (fun j => ‖p j‖))
    {Bshort Btorus Bplane : ℝ}
    (hShort : (∑' i : {i : I // short i}, ‖t i.val - p ⟨i.val, pick i.val⟩‖) ≤ Bshort)
    (hTorus : (∑' i : {i : I // ¬short i}, ‖t i.val‖) ≤ Btorus)
    (hPlane : (∑' j : {j : Σ i, L i // ¬isShort j.1 j.2}, ‖p j.val‖) ≤ Bplane) :
    ‖(∑' i, t i) - ∑' j, p j‖ ≤ Bshort + Btorus + Bplane := by
  let J := Σ i, L i
  let SPlane (j : J) := isShort j.1 j.2
  let e : {i : I // short i} ≃ {j : J // SPlane j} :=
    { toFun := fun i => ⟨⟨i.val, pick i.val⟩, (hLift _ _).mpr ⟨rfl, i.property⟩⟩
      invFun := fun j => ⟨j.val.1, ((hLift j.val.1 j.val.2).mp j.property).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨i, u⟩, hu⟩
        have he := (hLift i u).mp hu
        apply Subtype.ext
        exact congrArg (Sigma.mk i) he.1.symm }
  let ts (i : {i : I // short i}) := t i.val
  let ps (i : {i : I // short i}) := p (e i).val
  let tl (i : {i : I // ¬short i}) := t i.val
  let pl (j : {j : J // ¬SPlane j}) := p j.val
  have hTs : Summable (fun i => ‖ts i‖) := ht.comp_injective Subtype.val_injective
  have hPs : Summable (fun i => ‖ps i‖) := hp.comp_injective (Subtype.val_injective.comp e.injective)
  have hTl : Summable (fun i => ‖tl i‖) := ht.comp_injective Subtype.val_injective
  have hPl : Summable (fun j => ‖pl j‖) := hp.comp_injective Subtype.val_injective
  have hPair : Summable (fun i => ‖ts i - ps i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_sub_le _ _) (hTs.add hPs)
  have htSplit := ht.of_norm.tsum_subtype_add_tsum_subtype_compl {i | short i}
  change (∑' i, ts i) + (∑' i, tl i) = _ at htSplit
  have hpSplit := hp.of_norm.tsum_subtype_add_tsum_subtype_compl {j | SPlane j}
  change (∑' j : {j : J // SPlane j}, p j.val) + (∑' j, pl j) = _ at hpSplit
  rw [← e.tsum_eq (fun j => p j.val)] at hpSplit
  change (∑' i, ps i) + (∑' j, pl j) = _ at hpSplit
  rw [← htSplit, ← hpSplit]
  calc
    _ = ‖((∑' i, (ts i - ps i)) + ∑' i, tl i) - ∑' j, pl j‖ := by
      rw [Summable.tsum_sub hTs.of_norm hPs.of_norm]
      congr 1
      abel
    _ ≤ (‖∑' i, (ts i - ps i)‖ + ‖∑' i, tl i‖) + ‖∑' j, pl j‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ Bshort + Btorus + Bplane :=
      add_le_add (add_le_add ((norm_tsum_le_tsum_norm hPair).trans hShort)
        ((norm_tsum_le_tsum_norm hTl).trans hTorus)) ((norm_tsum_le_tsum_norm hPl).trans hPlane)

/-- Pair each short torus history with its unique short planar lift, and
sum the comparison with the two long tails over all connected orders.
The plane row is indexed by the actual relative lifts of the same
allocated history. The map on rows allows exterior alternation before
the norm when the two slot orders differ. -/
theorem physicalT3_uvSmoothChart_regular_sub_norm_of_liftMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s Bshort Btorus Bplane : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := Σ i : I, (a i).Lifts hT
    let short (i : I) := (a i).treeLength hT ((a i).shortestLift hT) < vacuumTreeSystole T / 4
    let SPlane (j : J) := (a j.1).treeLength hT j.2 < vacuumTreeSystole T / 4
    let C := SourcedJetChart (torusFirstStepModePeriodLattice T)
    ∀ (view : C → C) (plane : J → C),
      let t (i : I) := view (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i.val)
      let p (j : J) := view (plane j)
      Summable (fun i => ‖t i‖) → Summable (fun j => ‖p j‖) →
      (∑' i : {i : I // short i}, ‖t i.val - p ⟨i.val, (a i.val).shortestLift hT⟩‖) ≤ Bshort →
      (∑' i : {i : I // ¬short i}, ‖t i.val‖) ≤ Btorus →
      (∑' j : {j : J // ¬SPlane j}, ‖p j.val‖) ≤ Bplane →
      ‖(∑' i, t i) - ∑' j, p j‖ ≤ Bshort + Btorus + Bplane := by
  intro I a J short SPlane C view plane t p ht hp hShort hTorus hPlane
  exact norm_sub_tsum_lifts_le short (fun i u => (a i).treeLength hT u < vacuumTreeSystole T / 4)
    (fun i => (a i).shortestLift hT) (fun i u => (a i).shortLift_iff hT u)
    t p ht hp hShort hTorus hPlane

end TiltedIsing.Impl.RG.Packet3
