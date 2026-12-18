-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalExtendedProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPinTransport
import Mathlib.Tactic

/-! # The principal BBF profile on the kept section histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

private theorem principalRow_le_rootedRow (keep : Prop) [Decidable keep]
    (z : ℂ) (g r r' p q : ℝ) (hg : 0 ≤ g) (hr : 0 ≤ r) (he : r = r') (hp : p = q) :
    (if keep then ENNReal.ofReal (g * ‖z‖ * r * p) else 0) ≤
      ((ENNReal.ofReal g * ENNReal.ofReal r') * ‖(if keep then z else 0)‖ₑ) *
        ENNReal.ofReal q := by
  subst r'
  by_cases h : keep
  · rw [ite_eq_left h, ite_eq_left h, hp, ENNReal.ofReal_mul (by positivity : 0 ≤ g * ‖z‖ * r),
      ENNReal.ofReal_mul (by positivity : 0 ≤ g * ‖z‖), ENNReal.ofReal_mul hg,
      ofReal_norm]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right h]
    exact zero_le

private theorem principalExtended_bound
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (V : Finset (UVNativeFieldEndpoint T))
    (pinQ : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    {η M t v s sMax a u : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hv : 0 < v) (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hu : 0 < u)
    (δ L : ℝ≥0∞)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) :
    let extra (p : TorusFirstTreesInput T J[T]) :=
      ENNReal.ofReal (Real.exp (a^2*sMax/(2*u)) * Real.exp (u * vacuumTorusInputSize p))
    let keep {k : ℕ} (h : UVNativeFieldHistory T k) := h ∈ uvFieldLongPrincipalHistories k V
    (∀ k P (h : UVNativeTupleHistory (k := k) P), keep ⟨h.assign (n := 1) (fun _ => 0), rfl⟩ →
      uvPrincipalAllocatedPatchPrice C chart w G.twist η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
      (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)) ≤ L) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
        (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (extra p * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    ∀ slot : ∀ k (j : UVSmallTupleCarrier D T k), Fin j.2.val.degree,
      (∑' z : Σ k, UVSmallTupleCarrier D T k,
        ((ENNReal.ofReal (t ^ z.2.2.val.degree) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (z.2.2.val.regularLength D hT z.2.1 +
            (uvSectionEmitterDistance T 0 (z.2.2.val.emitter (slot z.1 z.2)).2 + 1)))))) *
          ‖(if keep (uvSmallTupleToField z.2) then
            physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              (uvSmallTupleToField z.2).val Fin.elim0 else 0)‖ₑ) *
          pinQ (z.2.2.val.emitter (slot z.1 z.2)).2) ≤
      (δ / (1-4*(L*δ/ENNReal.ofReal v))) *
        ∑' x, ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (uvSectionEmitterDistance T 0 x + 1)))) *
          pinQ x := by
  intro extra keep hpatch hline hsite slot
  let leg x := ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (uvSectionEmitterDistance T 0 x + 1)))) *
    pinQ x
  let keepTuple k P (h : UVNativeTupleHistory (k := k) P) :=
    keep ⟨h.assign (n := 1) (fun _ => 0), rfl⟩
  have hbase := uvPrincipalTuple_rootedMass_le_of_patchPrices Q hT cut w d hd hangle hcut G
    C chart hη hM ht hv δ L extra leg keepTuple hdet hpatch hline hsite
  have hh := uvPrincipalTuple_extendedRootProfile_le_of_reservedMass D β ξ hT cut G.twist C
    (∅ : Finset CoefficientRgEdge) hs hMax ha hu 0 pinQ
    ((δ / (1-4*(L*δ/ENNReal.ofReal v))) * ∑' x, leg x) keepTuple hbase (fun j => slot j.1 j.2)
  refine le_trans (le_of_eq (tsum_congr fun j => ?_)) hh
  congr 1
  congr 1
  apply congrArg enorm
  have hk : keep (uvSmallTupleToField j.2) ↔ keepTuple j.1
      (fun i => .inl (j.2.1 i).val) j.2.2.val := Iff.rfl
  by_cases hj : keep (uvSmallTupleToField j.2)
  · simp only [ite_eq_left (hk.mp hj), uvSmallTupleToField]
    exact ite_eq_left hj
  · simp only [ite_eq_right hj, ite_eq_right (fun h => hj (hk.mpr h))]

/-- The actual signed BBF factor obeys the extended profile on the same kept
small histories as the per-order, per-degree budget. The pin may vary across
histories and retains its exact original colour. -/
theorem uvFieldLongPrincipal_rootProfile_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (V : Finset (UVNativeFieldEndpoint T))
    (pin : (Fin (Fintype.card X[T]) × Fin 2) → ℝ) (hp : ∀ p, 0 ≤ pin p)
    {η M t v s sMax a u : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hv : 0 < v) (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hu : 0 < u)
    (δ L : ℝ≥0∞)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) :
    let extra (p : TorusFirstTreesInput T J[T]) :=
      ENNReal.ofReal (Real.exp (a^2*sMax/(2*u)) * Real.exp (u * vacuumTorusInputSize p))
    let keep {k : ℕ} (h : UVNativeFieldHistory T k) := h ∈ uvFieldLongPrincipalHistories k V
    (∀ k P (h : UVNativeTupleHistory (k := k) P), keep ⟨h.assign (n := 1) (fun _ => 0), rfl⟩ →
      uvPrincipalAllocatedPatchPrice C chart w G.twist η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
      (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)) ≤ L) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
        (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (extra p * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    ∀ slot : ∀ k (j : UVSmallTupleCarrier D T k), Fin j.2.val.degree,
      (∑' k, ∑' j : UVSmallTupleCarrier D T k, if keep (uvSmallTupleToField j) then
        ENNReal.ofReal (t ^ j.2.val.degree *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (uvSmallTupleToField j).val Fin.elim0‖ *
          Real.exp (a * Real.sqrt (s * (j.2.val.regularLength D hT j.1 +
            uvSectionEmitterDistance T 0 (j.2.val.emitter (slot k j)).2 + 1))) *
          pin (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val (slot k j))) else 0) ≤
      (δ / (1-4*(L*δ/ENNReal.ofReal v))) *
        ENNReal.ofReal (∑ p, pin p * Real.exp (a * Real.sqrt (s *
          (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0 + 1)))) := by
  intro extra keep hpatch hline hsite slot
  let pinQ x := ENNReal.ofReal (pin ((uvPrincipalEmitterEquiv T).symm x))
  let leg x := ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (uvSectionEmitterDistance T 0 x + 1)))) *
    pinQ x
  let g (k : ℕ) (j : UVSmallTupleCarrier D T k) := t ^ j.2.val.degree
  let d₀ (k : ℕ) (j : UVSmallTupleCarrier D T k) :=
    uvSectionEmitterDistance T 0 (j.2.val.emitter (slot k j)).2
  let ell (k : ℕ) (j : UVSmallTupleCarrier D T k) := j.2.val.regularLength D hT j.1
  let z (k : ℕ) (j : UVSmallTupleCarrier D T k) :=
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val Fin.elim0
  let r (k : ℕ) (j : UVSmallTupleCarrier D T k) :=
    Real.exp (a * Real.sqrt (s * (ell k j + d₀ k j + 1)))
  let p (k : ℕ) (j : UVSmallTupleCarrier D T k) :=
    pin (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val (slot k j))
  let f (k : ℕ) (j : UVSmallTupleCarrier D T k) :=
    (ENNReal.ofReal (g k j) * ENNReal.ofReal
      (Real.exp (a * Real.sqrt (s * (ell k j + (d₀ k j + 1)))))) *
      ‖(if keep (uvSmallTupleToField j) then z k j else 0)‖ₑ *
      pinQ (j.2.val.emitter (slot k j)).2
  have hf k j : (if keep (uvSmallTupleToField j) then
      ENNReal.ofReal (g k j * ‖z k j‖ * r k j * p k j) else 0) ≤ f k j := by
    have hpin : p k j = pin ((uvPrincipalEmitterEquiv T).symm (j.2.val.emitter (slot k j)).2) := by
      refine (congrArg pin ((uvPrincipalEmitterEquiv T).symm_apply_apply _).symm).trans ?_
      exact (congrArg (fun x => pin ((uvPrincipalEmitterEquiv T).symm x))
        (uvSmallTuple_emitter_eq_principalEmitter j (slot k j))).symm
    exact principalRow_le_rootedRow (keep (uvSmallTupleToField j)) (z k j) (g k j) (r k j) _ _ _
      (pow_nonneg ht _) (Real.exp_nonneg _)
      (congrArg (fun x => Real.exp (a * Real.sqrt (s * x))) (add_assoc (ell k j) (d₀ k j) 1)) hpin
  let cap := (δ / (1-4*(L*δ/ENNReal.ofReal v))) * ∑' x, leg x
  have hExtended : (∑' j : Σ k, UVSmallTupleCarrier D T k, f j.1 j.2) ≤ cap :=
    principalExtended_bound Q hT cut w d hd hangle hcut G C chart V pinQ hη hM
      ht hv hs hMax ha hu δ L hdet hpatch hline hsite slot
  calc
    _ ≤ ∑' k, ∑' j, f k j := ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum (hf k)
    _ = ∑' j : Σ k, UVSmallTupleCarrier D T k, f j.1 j.2 :=
      (ENNReal.tsum_sigma' (fun j : Σ k, UVSmallTupleCarrier D T k => f j.1 j.2)).symm
    _ ≤ cap := hExtended
    _ = _ := congrArg (fun B => (δ / (1-4*(L*δ/ENNReal.ofReal v))) * B)
      (uvPrincipalEmitter_tsum_pin T pin hp a s)

end TiltedIsing.Impl.RG.Packet3
